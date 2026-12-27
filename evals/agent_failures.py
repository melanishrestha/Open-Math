from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest import TestCase, main

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "integrations/prove2me"))
from catalogue_coverage import Builder, DEFAULT_URL, HERE, catalogue_coverage


class Publication(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.builder = Builder(HERE, DEFAULT_URL, workers=2)
        cls.builder.read_sources()
        cls.builder.read_results()
        cls.queue = json.loads((HERE / "inventory.json").read_text())

    def setUp(self):
        self.record = deepcopy(self.queue)
        self.rows = self.record["results"]

    def check(self):
        return catalogue_coverage(self.builder, self.record)

    def test_published_coverage(self):
        report = self.check()
        self.assertEqual(len(report["results"]), len(self.builder.results))
        self.assertFalse(report["other_inventory"])

    def test_promote_open_problem(self):
        row = next(r for r in self.rows if r["id"] == "erdos-11")
        row.update(status="lean_complete", proof=row["formalization"])
        with self.assertRaises(ValueError):
            self.check()

    def test_reuse_proof_under_another_title(self):
        self.rows[1]["declaration"] = self.rows[0]["declaration"]
        with self.assertRaises(ValueError):
            self.check()

    def test_omit_result(self):
        self.rows.pop()
        with self.assertRaises(ValueError):
            self.check()

    def test_stale_source_or_unknown_slug(self):
        for key, value in [("formalization", "../../deleted.lean"), ("catalogue", ["missing"])]:
            with self.subTest(key), self.assertRaises(ValueError):
                self.rows[0] = dict(self.queue["results"][0], **{key: value})
                self.check()


if __name__ == "__main__":
    main()
