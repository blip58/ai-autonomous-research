import unittest

from scripts.audit_axioms import audit


class AuditTests(unittest.TestCase):
    source = "theorem first : True := by trivial\nlemma second : True := by trivial"
    first = "'first' depends on axioms: [propext, Classical.choice, Quot.sound]"
    second = "'second' does not depend on any axioms"

    def test_complete(self):
        self.assertEqual(audit(self.source, self.first + "\n" + self.second), 2)

    def test_incomplete_or_untrusted(self):
        for line in ("", self.first, "'other' does not depend on any axioms",
                     "'second' depends on axioms: [sorryAx]",
                     "'second' depends on axioms: [propext, extraAxiom]"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                audit(self.source, self.first + "\n" + line)
