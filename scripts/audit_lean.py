"""Compare the compiled module inventory with Lean's transitive axiom reports."""
from collections import Counter
from pathlib import Path
import re
import sys
import tomllib


ALLOWED = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
# Lean generates these while compiling definitions. Inventory.lean still checks
# their transitive dependencies, as it does for every private helper and definition.
GENERATED = {
    ('PairGrid', 'Erdos11.pairValues.eq_1'),
    ('PairGrid', 'Erdos11.pairValues._proof_1'),
    ('PairGrid', 'Erdos11.squareOrder.eq_1'),
    ('ResidueGrid', 'Erdos11.residueSum.eq_1'),
    ('ResidueGrid', 'Erdos11.residueGraphCount.eq_1'),
    ('ResidueOverlap', 'Erdos11.residuePairMean.congr_simp'),
    ('ResidueOverlap', 'Erdos11.residueGraph.eq_1'),
    ('ResidueOverlap', 'Erdos11.residueRectangle.eq_1'),
    ('ResidueOverlap', 'Erdos11.residuePair.congr_simp'),
    ('ResidueOverlap', 'Erdos11.residuePairMean.eq_1'),
    ('ResidueOverlap', 'Erdos11.residuePair.eq_1'),
    ('ResidueOverlap', 'ZMod.castHom.congr_simp'),
    ('Pressure', 'Erdos11.Ordered.splitScore.eq_1'),
    ('Pressure', 'Erdos11.Ordered.splitScore.eq_2'),
    ('OrderedLemma', 'Erdos11.Ordered.independent.eq_1'),
    ('OrderedLemma', 'Erdos11.Ordered.compatible.congr_simp'),
    ('OrderedLemma', 'Erdos11.Ordered.mean.congr_simp'),
    ('OrderedLemma', 'Erdos11.Ordered.mean.eq_1'),
    ('OrderedLemma', 'Erdos11.Ordered.Z.eq_1'),
    ('OrderedLemma', 'Erdos11.Ordered.mean.eq_2'),
    ('OrderedLemma', 'Erdos11.Ordered.compatible.eq_1'),
    ('OrderedLemma', 'Erdos11.Ordered.success.eq_1'),
    ('SignedLift', 'Erdos11.signedPairWeight.eq_1'),
    ('Common', 'Erdos11.diffWeight.eq_1'),
    ('Common', 'Erdos11.sharedWeight.eq_1'),
    ('Clipping', 'Erdos11.crossBound.eq_1'),
    ('ReverseWeight', 'Erdos11.multiplicityOf.eq_1'),
    ('ReverseWeight', 'Erdos11.multiplicityOf.congr_simp'),
    ('WeightedClique', 'Erdos11.fourCliqueMass.eq_1'),
    ('ResidueMoment', 'ZMod.stdAddChar.congr_simp'),
    ('ResidueMoment', 'Erdos11.cyclicSum.eq_1'),
    ('ResidueMoment', 'Erdos11.cyclicSum.congr_simp'),
    ('Spectrum', 'Erdos11.spectralConvolution.eq_1'),
    ('Spectrum', 'Erdos11.spectrumEnergy.congr_simp'),
    ('PairMoment', 'Erdos11.square_hit_moment._proof_1'),
    ('Blocks', 'Erdos11.blockList.eq_1'),
    ('Blocks', 'Erdos11.blockList.eq_2'),
    ('Blocks', 'Erdos11.blockGrid.eq_1'),
    ('Blocks', 'Erdos11.blockGrid.eq_2'),
    ('Blocks', 'Erdos11.squareChain.eq_1'),
    ('Blocks', 'Erdos11.squareChain.eq_2'),
    ('Exact', 'Erdos11.smallerPairs.eq_1'),
    ('Cover', 'Erdos11.ExponentCover._proof_1'),
    ('Saturation', 'Erdos11.squareOrder._proof_1'),
    ('Gap', 'Erdos11.gap.eq_1'),
    ('Entropy', 'Erdos11.bitEntropy._proof_1'),
    ('Support', 'Erdos11.powerSum.eq_1'),
    ('Support', 'Erdos11.missed.eq_1'),
    ('WordCover', 'Erdos11.moreW.eq_1'),
    ('Diagonal', 'Erdos11.diagonalShift.eq_1'),
    ('Diagonal', 'Erdos11.oddGap.eq_1'),
}
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms: \[([^\]\n]+)\]|does not depend on any axioms)$")


def inventory(lines, targets, generated=GENERATED):
    """Identify exported theorems from the environment, independent of source layout."""
    names = {}
    compiler = set()
    for line in lines.splitlines():
        match line.split():
            case ['module', mod] if mod in targets and mod not in names:
                names[mod] = []
            case ['theorem', mod, name] if mod in names:
                key = mod, name
                if key in generated and key not in compiler:
                    compiler.add(key)
                elif key in generated:
                    raise ValueError(f'duplicate generated theorem {key}')
                else:
                    names[mod].append(name)
            case _:
                raise ValueError(f'invalid inventory entry {line!r}')
    if set(names) != set(targets) or compiler != generated:
        raise ValueError(f'incomplete inventory, modules {set(targets)-set(names)}, generated {generated-compiler}')
    return names


def audit(names, reports):
    declarations = Counter(names)
    if not declarations or any(value != 1 for value in declarations.values()):
        raise ValueError('missing or duplicate declarations')
    found = Counter()
    for line in reports.splitlines():
        if not line.startswith("'"):
            continue
        match = REPORT.fullmatch(line)
        if match is None:
            raise ValueError(f'unrecognized axiom report {line!r}')
        name, body = match.groups()
        deps = body.split(', ') if body else []
        if not set(deps) <= ALLOWED or len(set(deps)) != len(deps):
            raise ValueError(f'unapproved dependencies for {name} in {deps}')
        found[name] += 1
    if declarations != found:
        raise ValueError(f'axiom report mismatch, missing {declarations-found}, extra {found-declarations}')
    return len(names)


def main(root, reports):
    sources = {p.relative_to(root) for p in root.rglob('*.lean') if '.lake' not in p.parts}
    manifest = tomllib.loads((root / 'lakefile.toml').read_text())
    targets = manifest['defaultTargets']
    if (sources != {Path(name + '.lean') for name in targets}
            or len(targets) != len(sources)
            or set(targets) != {lib['name'] for lib in manifest['lean_lib']}):
        sys.exit(f'Update audit for modules {sources}')
    try:
        declarations = inventory((reports / 'inventory.txt').read_text(), targets)
    except ValueError as exc:
        sys.exit(f'Compiled inventory failed, {exc}')
    total = 0
    for mod in targets:
        try:
            total += audit(declarations[mod], (reports / mod).read_text())
        except ValueError as exc:
            sys.exit(f'{mod} failed axiom audit, {exc}')
    print(f'Checked {total} public theorems across {len(sources)} Lean modules.')


if __name__ == '__main__':
    main(Path(__file__).resolve().parents[1] / 'lean', Path(sys.argv[1]))
