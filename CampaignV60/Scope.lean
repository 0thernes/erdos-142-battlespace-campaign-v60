/-
SPDX-License-Identifier: Apache-2.0

Quantitative Roth recurrence. This module explicitly separates a family of
hyperplane systems with bounded slices from its numerical consequence.
-/
import CampaignV60.QuantitativeRothAllPrime

namespace CampaignV60.Scope

open QuantitativeRothAllPrime

/-- Given a system representing each positive value of R, and an upper bound
on every slice by the preceding value, the increment lemma supplies the
recurrence needed in the uniform bound. Constructing such systems from a
particular extremal problem is a separate obligation. -/
theorem bound_of_controlled_slices (p : Nat) (hp : 3 ≤ p) (R : Nat → Nat)
    (hsize : ∀ n, 1 ≤ n → R n < p ^ n)
    (hsystems : ∀ n, 1 ≤ n → 0 < R n →
      ∃ S : FpHyperplaneSystem p n, S.cardA = R n ∧
        ∀ i < p ^ n - 1, ∀ r < p, S.slice i r ≤ R (n - 1)) :
    ∀ n, n * R n ≤ 4 * p ^ n := by
  apply all_odd_prime_meshulam_roth_bound p hp R hsize
  intro n hn hpos hlt
  obtain ⟨S, hcard, hs⟩ := hsystems n hn hpos
  obtain ⟨i, hi, r, hr, hinc⟩ :=
    hyperplane_density_increment_all_odd_p S (by rw [hcard]; exact hpos)
      (by rw [hcard]; exact hlt)
  rw [hcard] at hinc
  have hs' : (S.slice i r : Int) ≤ (R (n - 1) : Int) :=
    Int.ofNat_le.mpr (hs i hi r hr)
  have hprod := Int.mul_le_mul_of_nonneg_left hs' (Int.natCast_nonneg p)
  apply Int.le_trans hinc
  apply Int.mul_le_mul_of_nonneg_left
  · omega
  · have hcast : (R n : Int) ≤ ((p ^ n : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.le_of_lt hlt)
    rw [Int.natCast_pow] at hcast
    exact Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr hcast)

/-- Strict size alone cannot replace the increment hypothesis. At p = 3
and n = 5, R(n) = 3^n - 1 breaks both the step and the proposed conclusion. -/
theorem strict_size_alone_fails :
    ∃ R : Nat → Nat, (∀ n, 1 ≤ n → R n < 3 ^ n) ∧
      (4 * 3 ^ 5 < 5 * R 5) ∧
      (2 * ((3 ^ 5 : Int) - (R 5 : Int)) * (3 * (R 4 : Int) - (R 5 : Int)) <
        (R 5 : Int) * (R 5 : Int) - (3 ^ 5 : Int)) := by
  refine ⟨fun n => 3 ^ n - 1, ?_, ?_, ?_⟩
  · intro n _
    have h : 0 < (3 : Nat) ^ n := Nat.pow_pos (by decide)
    dsimp
    omega
  · decide
  · decide

end CampaignV60.Scope
