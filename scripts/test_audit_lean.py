"""Regression tests for the axiom allowlist and compiled coverage checks."""
import unittest

from audit_lean import audit, inventory


class Audit(unittest.TestCase):
    names = ['Erdos11.a', 'Erdos11.b']
    first = "'Erdos11.a' depends on axioms: [propext, Quot.sound]\n"
    second = "'Erdos11.b' depends on axioms: [propext, Classical.choice, Quot.sound]\n"

    def test_subsets(self):
        self.assertEqual(audit(self.names, self.first + self.second), 2)
        self.assertEqual(audit(self.names, "'Erdos11.a' does not depend on any axioms\n" + self.second), 2)

    def test_forbidden(self):
        for name in ('sorryAx', 'Independent.assumption', 'propextX', 'ClassicalXchoice', 'QuotXsound'):
            with self.subTest(name), self.assertRaises(ValueError):
                audit(self.names, self.first + self.second.replace('Classical.choice', name))

    def test_coverage(self):
        for reports in (self.first, self.first+self.first+self.second, self.second+'invalid',
                        self.first+self.second+"'Erdos11.c' depends on axioms: [propext]"):
            with self.subTest(reports), self.assertRaises(ValueError):
                audit(self.names, reports)

    def test_compiled_names(self):
        # The last two originated in a probe with an attribute and extra whitespace.
        probe = ('module Example\ntheorem Example Erdos11.a\n'
                 'theorem Example Erdos11.missed\ntheorem Example Erdos11.also_missed\n')
        names = inventory(probe, ['Example'], set())['Example']
        self.assertEqual(len(names), 3)
        with self.assertRaises(ValueError):
            audit(names, self.first)
        with self.assertRaises(ValueError):
            audit(names + names, self.first)
        with self.assertRaises(ValueError):
            inventory(probe, ['Example', 'Missing'], set())

    def test_generated(self):
        probe = 'module X\ntheorem X Erdos11.f.eq_1\ntheorem X Erdos11.a\n'
        self.assertEqual(inventory(probe, ['X'], {('X', 'Erdos11.f.eq_1')}), {'X': ['Erdos11.a']})
        with self.assertRaises(ValueError):
            inventory(probe, ['X'], {('X', 'Erdos11.other.eq_1')})
        with self.assertRaises(ValueError):
            inventory(probe + 'wrong format', ['X'], set())


if __name__ == '__main__':
    unittest.main()
