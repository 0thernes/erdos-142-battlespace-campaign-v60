# SPDX-License-Identifier: Apache-2.0
"""Regression controls for the audit parser and the scope of the density recurrence."""

import unittest

import check_lean as check


class AuditTest(unittest.TestCase):
    def test_reports(self):
        names = check.names()
        self.assertEqual(len(names), 78)
        self.assertIn("CampaignV60.ShiftedBound.shifted_of_counts", names)
        self.assertIn("CampaignV60.ShiftedBound.shift_three_fails", names)
        self.assertIn("CampaignV60.RawMoments.bound_of_counts", names)
        self.assertIn("CampaignV60.RawMoments.square_profile", names)
        plain = f"'{names[0]}' does not depend on any axioms"
        line = f"'{names[1]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        valid = plain + "\n" + line
        check.audit(0, valid, names[:2])
        check.audit(0, valid.replace(", ", ",\n "), names[:2])
        rejected = [
            (1, valid), (0, ""), (0, plain), (0, valid + "\n" + line),
            (0, line + "\n" + plain), (0, plain + "\n" + plain),
            (0, valid.replace(names[0], "Unexpected")),
            (0, valid.replace("propext", "sorryAx")),
            (0, valid.replace("propext", "CampaignV60.unlisted")),
            (0, valid.replace("Classical.choice", "\n CampaignV60.unlisted")),
            (0, valid.replace("propext", "Classical.choice")),
            (0, valid.replace("Quot.sound", "Lean.ofReduceBool")),
            (0, valid.rstrip("]")), (0, valid + "\nerror: test"),
        ]
        for status, out in rejected:
            with self.subTest(code=status, text=out), self.assertRaises(ValueError):
                check.audit(status, out, names[:2])

    def test_tamper_reason(self):
        reason = "Probe.lean:29:8: error: declaration uses " + check.SORRY
        check.check_diagnostic(1, reason, 29)
        for status, out in [
            (0, reason), (2, reason), (1, ""), (1, "missing imports"),
            (1, reason.replace("29", "23")), (1, reason.replace("Probe", "Other")),
            (1, reason + "\nerror: other failure"), (1, "unexpected token"),
        ]:
            with self.subTest(code=status, text=out), self.assertRaises(ValueError):
                check.check_diagnostic(status, out, 29)

    def test_recurrence_is_essential(self):
        # R(n) = 3^n - 1 satisfies strict size, yet fails the recurrence and conclusion.
        p, n = 3, 5
        a, prev = p**n - 1, p**(n - 1) - 1
        self.assertLess(a, p**n)
        self.assertGreater(a*a - p**n, 2 * (p**n - a) * (p * prev - a))
        self.assertGreater(n * a, 4 * p**n)


if __name__ == "__main__":
    unittest.main()
