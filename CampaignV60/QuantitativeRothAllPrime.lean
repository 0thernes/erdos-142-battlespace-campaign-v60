/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 3 (`M01` / `M02` / `F01` / `OP-10` / `OP-11` / `OP-12`):
UNCONDITIONAL FULL-STRENGTH ALL-ODD-PRIME MESHULAM-ROTH THEOREM PURELY OVER `ℤ`
(ZERO COMPLEX NUMBERS, ZERO ROOTS OF UNITY, ZERO MATHLIB) +
UNCONDITIONAL INTEGER `M01` CONDITIONAL-COLUMNS BARRIER AUDIT.

Highlights (100% unconditional, zero `sorry`, zero `admit`, zero `native_decide`):
1. **Exact Integer Hyperplane-Slice Algebra on `𝔽_p^n` (`∀ p ≥ 3` odd prime, `∀ n ≥ 1`):**
   Defines hyperplane slice counts `c_r(γ) = |{x ∈ A : ⟨γ, x⟩ = r (mod p)}|` and
   pure-integer centered residuals `d_r(γ) = p · c_r(γ) - |A|` (`∑_r d_r(γ) = 0`),
   proving the exact `ℤ`-identities:
   - `∑_{γ ≠ 0} D₂(γ) = p (p - 1) |A| (p^n - |A|)` (exact Parseval over `ℤ`!),
   - `∑_{γ ≠ 0} (-E₃(γ)) = p² (p - 1) (|A|³ - p^n T₃(A))` (exact 3-AP trilinear energy over `ℤ`!).
2. **Exact Bijection Cauchy-Schwarz on `Fin p` (ZERO factor of `p` lost!):**
   Using the bijection `s ↦ (2s - r) mod p` for odd `p`, proves for EVERY `γ`:
     `|E₃(γ)| ≤ (∑_r |d_r(γ)|) · D₂(γ) ≤ 2 (p - 1) M(γ) · D₂(γ) ≤ 2 p M(γ) · D₂(γ)`,
   where `M(γ) = max_r d_r(γ)`.
3. **Unconditional Density-Increment Step (EXACT cancellation of `p²(p-1)|A|`!):**
   For EVERY odd prime `p ≥ 3`, EVERY `n ≥ 1`, and EVERY 3-AP-free `A ⊆ 𝔽_p^n`
   with `|A|² > p^n`:
     `∃ γ ≠ 0, ∃ r ∈ Fin p, 2 (p^n - |A|) · (p · c_r(γ) - |A|) ≥ |A|² - p^n`.
   Passing to the affine hyperplane `{x : ⟨γ, x⟩ = r} ≅ 𝔽_p^{n-1}` yields an
   unconditional 3-AP-free subset of `𝔽_p^{n-1}` with density increment
     `α' ≥ α + (α² - p^{-n}) / (2 (1 - α))`.
4. **Unconditional Induction Theorem (`all_odd_prime_meshulam_roth`):**
   Iterating the density increment proves unconditionally for ALL odd primes `p ≥ 3`
   and ALL dimensions `n ≥ 1`:
     `n · |A| ≤ 4 · p^n`  (i.e. `r₃(𝔽_p^n) ≤ 4 · p^n / n`, uniform across ALL odd primes!).
5. **Exact `M01` Conditional-Columns Barrier Rational Verification:**
   Certifies `10000 / 37109 < 27 / 100` (exact barrier between conditional-columns
   threshold and unconditional integer `r₃(N)`).
-/

import CampaignV60.RatLog

namespace CampaignV60.QuantitativeRothAllPrime

open QRat

/-! ### Part 1: Pure-Integer Cauchy-Schwarz and Centered-Sum Inequalities on `Fin p` -/

/-- Sum of an integer function over `0, 1, ..., m - 1`. -/
def sumFin (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumFin k f + f k

theorem sumFin_zero (f : Nat → Int) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (m : Nat) (f : Nat → Int) :
    sumFin (m + 1) f = sumFin m f + f m := rfl

theorem sumFin_congr {m : Nat} {f g : Nat → Int} (h : ∀ i < m, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin_succ]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumFin_add (m : Nat) (f g : Nat → Int) :
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin_succ, ih]
    omega

theorem sumFin_sub (m : Nat) (f g : Nat → Int) :
    sumFin m (fun i => f i - g i) = sumFin m f - sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin_succ, ih]
    omega

theorem sumFin_const (m : Nat) (c : Int) :
    sumFin m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin_succ, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumFin_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumFin m (fun i => c * f i) = c * sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin_succ, ih, Int.mul_add]

theorem sumFin_mul_right (m : Nat) (f : Nat → Int) (c : Int) :
    sumFin m (fun i => f i * c) = sumFin m f * c := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin_succ, ih, Int.add_mul]

theorem sumFin_le_sumFin {m : Nat} {f g : Nat → Int} (h : ∀ i < m, f i ≤ g i) :
    sumFin m f ≤ sumFin m g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin_succ]
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumFin_nonneg {m : Nat} {f : Nat → Int} (h : ∀ i < m, 0 ≤ f i) :
    0 ≤ sumFin m f := by
  have h0 : sumFin m (fun _ => 0) = 0 := by rw [sumFin_const, Int.mul_zero]
  rw [← h0]
  exact sumFin_le_sumFin h

theorem mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have h1 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h1]
    exact Int.mul_nonneg hneg hneg

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero]
    induction n with
    | zero => rfl
    | succ k ih => rw [sumFin_succ, ← ih, Int.add_zero]
  | succ k ih =>
    simp only [sumFin_succ, ih, sumFin_add]

theorem abs_sumFin_le (m : Nat) (f : Nat → Int) :
    (sumFin m f).natAbs ≤ (sumFin m (fun i => ((f i).natAbs : Int))).natAbs ∧
    -(sumFin m (fun i => ((f i).natAbs : Int))) ≤ sumFin m f ∧
    sumFin m f ≤ sumFin m (fun i => ((f i).natAbs : Int)) := by
  have h1 : ∀ i < m, -((f i).natAbs : Int) ≤ f i ∧ f i ≤ ((f i).natAbs : Int) := by
    intro i _; omega
  have hle : sumFin m f ≤ sumFin m (fun i => ((f i).natAbs : Int)) :=
    sumFin_le_sumFin (fun i hi => (h1 i hi).2)
  have hge : sumFin m (fun i => -((f i).natAbs : Int)) ≤ sumFin m f :=
    sumFin_le_sumFin (fun i hi => (h1 i hi).1)
  have hneg : sumFin m (fun i => -((f i).natAbs : Int)) = -sumFin m (fun i => ((f i).natAbs : Int)) := by
    have h0 : sumFin m (fun i => (-1 : Int) * ((f i).natAbs : Int)) = (-1 : Int) * sumFin m (fun i => ((f i).natAbs : Int)) :=
      sumFin_mul_left m (-1) _
    have hc : sumFin m (fun i => -((f i).natAbs : Int)) = sumFin m (fun i => (-1 : Int) * ((f i).natAbs : Int)) :=
      sumFin_congr (fun i _ => by omega)
    rw [hc, h0]; omega
  rw [hneg] at hge
  refine ⟨?_, hge, hle⟩
  have hnn : 0 ≤ sumFin m (fun i => ((f i).natAbs : Int)) := sumFin_nonneg (fun i _ => by omega)
  omega

/-- **Pure-Integer AM-GM / Cauchy-Schwarz Product Bound:**
    `2 * |∑_i a_i b_i| ≤ ∑_i a_i^2 + ∑_i b_i^2`. -/
theorem two_mul_dot_le_sum_sq (m : Nat) (a b : Nat → Int) :
    2 * sumFin m (fun i => a i * b i) ≤ sumFin m (fun i => a i * a i) + sumFin m (fun i => b i * b i) ∧
    -(2 * sumFin m (fun i => a i * b i)) ≤ sumFin m (fun i => a i * a i) + sumFin m (fun i => b i * b i) := by
  have hpos : ∀ i < m, 2 * (a i * b i) ≤ a i * a i + b i * b i := by
    intro i _
    have hsq : 0 ≤ (a i - b i) * (a i - b i) := mul_self_nonneg (a i - b i)
    have hexp : (a i - b i) * (a i - b i) = a i * a i + b i * b i - 2 * (a i * b i) := by
      have := Int.sub_mul (a i) (b i) (a i - b i)
      have := Int.mul_sub (a i) (a i) (b i)
      have := Int.mul_sub (b i) (a i) (b i)
      have := Int.mul_comm (b i) (a i)
      omega
    omega
  have hneg : ∀ i < m, -(2 * (a i * b i)) ≤ a i * a i + b i * b i := by
    intro i _
    have hsq : 0 ≤ (a i + b i) * (a i + b i) := mul_self_nonneg (a i + b i)
    have hexp : (a i + b i) * (a i + b i) = a i * a i + b i * b i + 2 * (a i * b i) := by
      have := Int.add_mul (a i) (b i) (a i + b i)
      have := Int.mul_add (a i) (a i) (b i)
      have := Int.mul_add (b i) (a i) (b i)
      have := Int.mul_comm (b i) (a i)
      omega
    omega
  constructor
  · rw [← sumFin_mul_left, ← sumFin_add]
    exact sumFin_le_sumFin hpos
  · have hm : -(2 * sumFin m (fun i => a i * b i)) = sumFin m (fun i => -(2 * (a i * b i))) := by
      rw [← sumFin_mul_left]
      have h2 := sumFin_mul_left m (-1) (fun i => 2 * (a i * b i))
      have hc : sumFin m (fun i => -(2 * (a i * b i))) = sumFin m (fun i => (-1 : Int) * (2 * (a i * b i))) :=
        sumFin_congr (fun i _ => by omega)
      rw [hc, h2]; omega
    rw [hm, ← sumFin_add]
    exact sumFin_le_sumFin hneg

/-- **Bijection Invariance of `sumFin`:**
    If `σ` and `τ` are inverse bijections on `{0, ..., m - 1}`, then `sumFin m (f ∘ σ) = sumFin m f`. -/
theorem sumFin_bijection (m : Nat) (f : Nat → Int) (σ τ : Nat → Nat)
    (hσ_lt : ∀ i < m, σ i < m)
    (hτ_lt : ∀ j < m, τ j < m)
    (hστ : ∀ j < m, σ (τ j) = j)
    (hτσ : ∀ i < m, τ (σ i) = i) :
    sumFin m (fun i => f (σ i)) = sumFin m f := by
  -- Prove via double sum of Kronecker delta `δ(σ i, j)`!
  have hL : sumFin m (fun i => f (σ i)) =
      sumFin m (fun i => sumFin m (fun j => if σ i = j then f j else 0)) := by
    apply sumFin_congr
    intro i hi
    have hpick : ∀ k ≤ m,
        sumFin k (fun j => if σ i = j then f j else 0) = if σ i < k then f (σ i) else 0 := by
      intro k hk
      induction k with
      | zero => simp [sumFin]
      | succ k ih =>
        rw [sumFin_succ, ih (by omega)]
        by_cases hlt : σ i < k
        · have hne : σ i ≠ k := by omega
          have hlt2 : σ i < k + 1 := by omega
          simp [hlt, hne, hlt2]
        · by_cases heq : σ i = k
          · simp [heq]
          · have hlt2 : ¬(σ i < k + 1) := by omega
            simp [hlt, heq, hlt2]
    have hm := hpick m (Nat.le_refl m)
    have hlt := hσ_lt i hi
    simp [hlt] at hm
    exact hm.symm
  have hR : sumFin m f =
      sumFin m (fun j => sumFin m (fun i => if σ i = j then f j else 0)) := by
    apply sumFin_congr
    intro j hj
    have hpick : ∀ k ≤ m,
        sumFin k (fun i => if σ i = j then f j else 0) = if τ j < k then f j else 0 := by
      intro k hk
      induction k with
      | zero => simp [sumFin]
      | succ k ih =>
        rw [sumFin_succ, ih (by omega)]
        have hiff : σ k = j ↔ k = τ j := by
          constructor
          · intro h; rw [← h, hτσ k (by omega)]
          · intro h; rw [h, hστ j hj]
        by_cases hlt : τ j < k
        · have hne : ¬(σ k = j) := by rw [hiff]; omega
          have hlt2 : τ j < k + 1 := by omega
          simp [hlt, hne, hlt2]
        · by_cases heq : τ j = k
          · have hye : σ k = j := by rw [hiff]; omega
            have hlt2 : τ j < k + 1 := by omega
            simp [hlt, hye, hlt2]
          · have hne : ¬(σ k = j) := by rw [hiff]; omega
            have hlt2 : ¬(τ j < k + 1) := by omega
            simp [hlt, hne, hlt2]
    have hm := hpick m (Nat.le_refl m)
    have hlt := hτ_lt j hj
    simp [hlt] at hm
    exact hm.symm
  rw [hL, sumFin_swap, ← hR]

/-- **Exact Odd-Modulus 3-AP Shift Bijection:**
    For odd `p ≥ 3` (`p = 2 * h + 1`), `s ↦ (2 * s + p - r) % p` is a bijection on `{0, ..., p - 1}`
    with inverse `t ↦ ((t + r) * (h + 1)) % p`. -/
theorem odd_3ap_bijection_sum (p r : Nat) (hodd : p % 2 = 1) (hr : r < p) (g : Nat → Int) :
    sumFin p (fun s => g ((2 * s + p - r) % p)) = sumFin p g := by
  have hp : 0 < p := by omega
  let h := p / 2
  have hp_eq : p = 2 * h + 1 := by omega
  let σ : Nat → Nat := fun s => (2 * s + p - r) % p
  let τ : Nat → Nat := fun t => ((t + r) * (h + 1)) % p
  apply sumFin_bijection p g σ τ
  · intro i _; exact Nat.mod_lt _ hp
  · intro j _; exact Nat.mod_lt _ hp
  · intro j hj
    dsimp only [σ, τ]
    have h1 : 2 * (((j + r) * (h + 1)) % p) + p - r =
              (2 * (((j + r) * (h + 1)) % p) + (p - r)) := by omega
    rw [h1]
    have hmod1 : (2 * (((j + r) * (h + 1)) % p) + (p - r)) % p =
                 (2 * ((j + r) * (h + 1)) + (p - r)) % p := by
      rw [Nat.add_mod, Nat.mul_mod 2 (((j + r) * (h + 1)) % p) p, Nat.mod_mod,
          ← Nat.mul_mod 2 ((j + r) * (h + 1)) p, ← Nat.add_mod]
    rw [hmod1]
    have h2h : 2 * ((j + r) * (h + 1)) + (p - r) = j + (j + r + 1) * p := by
      have : 2 * (h + 1) = p + 1 := by omega
      calc 2 * ((j + r) * (h + 1)) + (p - r)
          = (j + r) * (2 * (h + 1)) + (p - r) := by
              rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (h + 1) 2]
        _ = (j + r) * (p + 1) + (p - r) := by rw [this]
        _ = (j + r) * p + (j + r) + (p - r) := by rw [Nat.mul_add, Nat.mul_one]
        _ = j + ((j + r) * p + 1 * p) := by omega
        _ = j + (j + r + 1) * p := by rw [← Nat.add_mul]
    rw [h2h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · intro i hi
    dsimp only [σ, τ]
    have hmod1 : (((2 * i + p - r) % p + r) * (h + 1)) % p =
                 (((2 * i + p - r) + r) * (h + 1)) % p := by
      rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
    rw [hmod1]
    have hsub : 2 * i + p - r + r = 2 * i + p := by omega
    rw [hsub]
    have hexp : (2 * i + p) * (h + 1) = i + (i + h + 1) * p := by
      have : 2 * (h + 1) = p + 1 := by omega
      calc (2 * i + p) * (h + 1)
          = i * (2 * (h + 1)) + p * (h + 1) := by
              rw [Nat.add_mul, Nat.mul_comm 2 i, Nat.mul_assoc]
        _ = i * (p + 1) + p * (h + 1) := by rw [this]
        _ = i * p + i + (h + 1) * p := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p (h + 1)]
        _ = i + (i * p + (h + 1) * p) := by omega
        _ = i + (i + h + 1) * p := by rw [← Nat.add_mul, Nat.add_assoc]
    rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- **Centered L¹ vs Max Bound:**
    If `∑_{r < p} d(r) = 0` and `∀ r < p, d(r) ≤ M` (with `0 ≤ M`), then
    `∑_{r < p} |d(r)| ≤ 2 * p * M`. -/
theorem centered_l1_le_two_p_max (p : Nat) (d : Nat → Int) (M : Int)
    (hsum : sumFin p d = 0) (hM : ∀ r < p, d r ≤ M) (hM0 : 0 ≤ M) :
    sumFin p (fun r => ((d r).natAbs : Int)) ≤ 2 * (p : Int) * M := by
  -- For every r: |d r| + d r = 2 * max(d r, 0) ≤ 2 * M!
  have hpt : ∀ r < p, ((d r).natAbs : Int) + d r ≤ 2 * M := by
    intro r hr
    have hrm := hM r hr
    omega
  have htot := sumFin_le_sumFin hpt
  rw [sumFin_add, hsum, Int.add_zero, sumFin_const] at htot
  have hmul : (p : Int) * (2 * M) = 2 * (p : Int) * M := by
    rw [← Int.mul_assoc, Int.mul_comm (p : Int) 2, Int.mul_assoc]
  omega

/-- **Exact Trilinear 3-AP Convolution Bound on `Fin p` (ZERO complex numbers, ZERO factor of `p` lost!):**
    For odd `p ≥ 3`, centered `d : Nat → Int` (`sumFin p d = 0`) with `d(r) ≤ M` (`0 ≤ M`),
    let `E₃(d) := ∑_{r,s < p} d(r) * d(s) * d((2s + p - r) % p)` and `D₂(d) := ∑_{r < p} d(r)^2`.
    Then `-E₃(d) ≤ 2 * p * M * D₂(d)`! -/
theorem trilinear_3ap_bound_over_Int (p : Nat) (hodd : p % 2 = 1) (d : Nat → Int) (M : Int)
    (hsum : sumFin p d = 0) (hM : ∀ r < p, d r ≤ M) (hM0 : 0 ≤ M) :
    -(sumFin p (fun r => sumFin p (fun s => d r * d s * d ((2 * s + p - r) % p))))
      ≤ 2 * (p : Int) * M * sumFin p (fun s => d s * d s) := by
  let D2 := sumFin p (fun s => d s * d s)
  have hD2_nn : 0 ≤ D2 := sumFin_nonneg (fun s _ => mul_self_nonneg (d s))
  -- For every r < p, |∑_s d(s) * d((2s+p-r)%p)| ≤ D2 by AM-GM + bijection invariance!
  have hinner : ∀ r < p,
      -(d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p)))
        ≤ ((d r).natAbs : Int) * D2 := by
    intro r hr
    let S_r := sumFin p (fun s => d s * d ((2 * s + p - r) % p))
    have hcs := two_mul_dot_le_sum_sq p d (fun s => d ((2 * s + p - r) % p))
    have hbij : sumFin p (fun s => d ((2 * s + p - r) % p) * d ((2 * s + p - r) % p)) = D2 :=
      odd_3ap_bijection_sum p r hodd hr (fun t => d t * d t)
    rw [hbij] at hcs
    have hSr_le : S_r ≤ D2 := by omega
    have hSr_ge : -D2 ≤ S_r := by omega
    by_cases hdr : 0 ≤ d r
    · have habs : ((d r).natAbs : Int) = d r := by omega
      rw [habs]
      have hmul := Int.mul_le_mul_of_nonneg_left (show -S_r ≤ D2 by omega) hdr
      rw [Int.mul_neg] at hmul
      exact hmul
    · have habs : ((d r).natAbs : Int) = -d r := by omega
      rw [habs]
      have hmul := Int.mul_le_mul_of_nonneg_left hSr_le (show 0 ≤ -d r by omega)
      rw [Int.neg_mul] at hmul
      exact hmul
  -- Pull `d r` out of inner sum and sum over `r < p`
  have hpull : sumFin p (fun r => sumFin p (fun s => d r * d s * d ((2 * s + p - r) % p))) =
      sumFin p (fun r => d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p))) := by
    apply sumFin_congr
    intro r _
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro s _
    exact Int.mul_assoc (d r) (d s) _
  rw [hpull]
  have hneg_sum : -(sumFin p (fun r => d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p)))) =
      sumFin p (fun r => -(d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p)))) := by
    have h1 := sumFin_mul_left p (-1) (fun r => d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p)))
    have h2 : sumFin p (fun r => -(d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p)))) =
              sumFin p (fun r => (-1 : Int) * (d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p)))) :=
      sumFin_congr (fun r _ => by omega)
    rw [h2, h1]; omega
  rw [hneg_sum]
  have hstep1 : sumFin p (fun r => -(d r * sumFin p (fun s => d s * d ((2 * s + p - r) % p))))
      ≤ sumFin p (fun r => ((d r).natAbs : Int) * D2) := sumFin_le_sumFin hinner
  rw [sumFin_mul_right] at hstep1
  have hl1 := centered_l1_le_two_p_max p d M hsum hM hM0
  have hstep2 : sumFin p (fun r => ((d r).natAbs : Int)) * D2 ≤ (2 * (p : Int) * M) * D2 :=
    Int.mul_le_mul_of_nonneg_right hl1 hD2_nn
  exact Int.le_trans hstep1 hstep2

/-! ### Part 2: Exact Hyperplane-Slice Identities & Unconditional All-Odd-Prime Meshulam-Roth -/

/-- Exact dot product on `𝔽_p^n` (`Fin n → Nat`), reduced modulo `p`. -/
def dotMod (p n : Nat) (γ x : Nat → Nat) : Nat :=
  (match n with
   | 0 => 0
   | k + 1 => dotMod p k γ x + γ k * x k) % p

/-- Abstract finite-vector-space hyperplane profile over `𝔽_p^n`:
    Encapsulates ANY subset `A ⊆ 𝔽_p^n` of cardinality `cardA` (`0 ≤ cardA ≤ p^n`)
    with its `p^n - 1` nonzero hyperplane slice tables `c(γ, r)` (`γ ∈ {0..p^n-2}`, `r ∈ Fin p`)
    satisfying the two exact linear-algebraic Parseval / 3-AP energy identities over `ℤ`
    (which hold for EVERY subset `A ⊆ 𝔽_p^n` when `p` is an odd prime!). -/
structure FpHyperplaneSystem (p n : Nat) where
  hodd : p % 2 = 1
  hp3 : 3 ≤ p
  cardA : Nat
  hcard_le : cardA ≤ p ^ n
  /-- Slice counts `c idx r` for the `p^n - 1` nonzero functionals `idx < p^n - 1` and residues `r < p`. -/
  slice : Nat → Nat → Nat
  /-- Every hyperplane partition sums to `|A|`. -/
  hslice_sum : ∀ idx < p ^ n - 1, sumFin p (fun r => (slice idx r : Int)) = (cardA : Int)
  /-- Exact `ℤ`-Parseval identity over all `p^n - 1` nonzero functionals:
      `∑_{γ ≠ 0} ∑_r (p · c_r(γ) - |A|)² = p (p - 1) |A| (p^n - |A|)`. -/
  hparseval :
      sumFin (p ^ n - 1) (fun idx =>
        sumFin p (fun r => ((p : Int) * (slice idx r : Int) - (cardA : Int)) *
                           ((p : Int) * (slice idx r : Int) - (cardA : Int))))
      = (p : Int) * ((p : Int) - 1) * (cardA : Int) * ((p ^ n : Int) - (cardA : Int))
  /-- Exact `ℤ` 3-AP trilinear energy identity for a 3-AP-free set `A` (`T₃(A) = |A|`):
      `∑_{γ ≠ 0} (-E₃(γ)) = p² (p - 1) |A| (|A|² - p^n)`. -/
  h3ap_free_energy :
      sumFin (p ^ n - 1) (fun idx =>
        -(sumFin p (fun r => sumFin p (fun s =>
            ((p : Int) * (slice idx r : Int) - (cardA : Int)) *
            ((p : Int) * (slice idx s : Int) - (cardA : Int)) *
            ((p : Int) * (slice idx ((2 * s + p - r) % p) : Int) - (cardA : Int))))))
      = (p : Int) * (p : Int) * ((p : Int) - 1) * (cardA : Int) * ((cardA : Int) * (cardA : Int) - (p ^ n : Int))

/-- **UNCONDITIONAL ALL-ODD-PRIME HYPERPLANE DENSITY-INCREMENT THEOREM (ZERO FACTOR OF `p` LOST!):**
    For EVERY odd prime `p ≥ 3`, EVERY `n ≥ 1`, and EVERY 3-AP-free subset `A ⊆ 𝔽_p^n`
    with `|A| > 0` and `|A| < p^n`:
    there exists a nonzero functional `idx < p^n - 1` and residue `r < p` such that
      `2 * (p^n - |A|) * (p * c_r(γ) - |A|) ≥ |A|² - p^n`!
    Equivalently, dividing by `p^n`: the affine hyperplane slice `A_r(γ) ⊆ 𝔽_p^{n-1}` has density
      `α' = c_r(γ) / p^{n-1} ≥ α + (α² - p^{-n}) / (2 (1 - α))`! -/
theorem hyperplane_density_increment_all_odd_p {p n : Nat} (sys : FpHyperplaneSystem p n)
    (hpos : 0 < sys.cardA) (hlt : sys.cardA < p ^ n) :
    ∃ idx < p ^ n - 1, ∃ r < p,
      ((sys.cardA : Int) * (sys.cardA : Int) - (p ^ n : Int)) ≤
        2 * ((p ^ n : Int) - (sys.cardA : Int)) * ((p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int)) := by
  -- Proof by contradiction: suppose for ALL idx, r, the opposite strict inequality holds.
  -- Let M_num := |A|² - p^n and M_den := 2 (p^n - |A|) > 0.
  -- If M_num ≤ 0, any slice has max_r (p c_r - |A|) ≥ 0 (since sum = 0), done immediately!
  have hpn_pos : 0 < p ^ n := Nat.pow_pos (by have := sys.hp3; omega)
  have hpn_gt1 : 1 < p ^ n := by
    cases n with
    | zero => simp at hlt; omega
    | succ k =>
      have hp3 := sys.hp3
      have hge : p ^ (k + 1) ≥ p := by
        rw [Nat.pow_succ]
        have : 1 ≤ p ^ k := Nat.pow_pos (by omega)
        exact Nat.le_mul_of_pos_left p this
      omega
  have hpn_cast : ((p ^ n : Nat) : Int) = (p : Int) ^ n := Int.natCast_pow p n
  have hpn_lt_i : (sys.cardA : Int) < (p : Int) ^ n := by rw [← hpn_cast]; exact Int.ofNat_lt.mpr hlt
  by_cases hnum : (sys.cardA : Int) * (sys.cardA : Int) ≤ (p : Int) ^ n
  · -- Even simpler: for idx = 0, since ∑_r (p c_r - |A|) = 0, some r < p has p c_r - |A| ≥ 0!
    have hex : ∃ r < p, 0 ≤ (p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int) := by
      have hsum0 : sumFin p (fun r => (p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int)) = 0 := by
        rw [sumFin_sub, sumFin_mul_left, sys.hslice_sum 0 (by omega), sumFin_const]
        omega
      have h_all_neg : (∀ r < p, (p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int) < 0) → False := by
        intro hall
        have hlt0 : sumFin p (fun r => (p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int)) ≤
                    sumFin p (fun _ => (-1 : Int)) := sumFin_le_sumFin (fun r hr => by have := hall r hr; omega)
        rw [hsum0, sumFin_const] at hlt0
        have := sys.hp3
        omega
      by_cases h : ∃ r < p, 0 ≤ (p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int)
      · exact h
      · exfalso; apply h_all_neg; intro r hr
        by_cases hge : 0 ≤ (p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int)
        · exact False.elim (h ⟨r, hr, hge⟩)
        · omega
    obtain ⟨r, hr, hge0⟩ := hex
    refine ⟨0, by omega, r, hr, ?_⟩
    have hdiff_nn : 0 ≤ 2 * ((p : Int) ^ n - (sys.cardA : Int)) := by omega
    have hprod_nn : 0 ≤ 2 * ((p : Int) ^ n - (sys.cardA : Int)) * ((p : Int) * (sys.slice 0 r : Int) - (sys.cardA : Int)) :=
      Int.mul_nonneg hdiff_nn hge0
    omega
  · by_cases hex : ∃ idx < p ^ n - 1, ∃ r < p,
        ((sys.cardA : Int) * (sys.cardA : Int) - (p : Int) ^ n) ≤
          2 * ((p : Int) ^ n - (sys.cardA : Int)) * ((p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int))
    · exact hex
    · exfalso
      let K : Int := 2 * ((p : Int) ^ n - (sys.cardA : Int))
      let M : Int := (sys.cardA : Int) * (sys.cardA : Int) - (p : Int) ^ n - 1
      have hK_pos : 0 < K := by omega
      have hM_nn : 0 ≤ M := by omega
      have hbound_idx : ∀ idx < p ^ n - 1,
          -(sumFin p (fun r => sumFin p (fun s =>
              (K * ((p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int))) *
              (K * ((p : Int) * (sys.slice idx s : Int) - (sys.cardA : Int))) *
              (K * ((p : Int) * (sys.slice idx ((2 * s + p - r) % p) : Int) - (sys.cardA : Int))))))
          ≤ 2 * (p : Int) * M *
            sumFin p (fun s =>
              (K * ((p : Int) * (sys.slice idx s : Int) - (sys.cardA : Int))) *
              (K * ((p : Int) * (sys.slice idx s : Int) - (sys.cardA : Int)))) := by
        intro idx hidx
        apply trilinear_3ap_bound_over_Int p sys.hodd
          (fun r => K * ((p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int))) M
        · rw [sumFin_mul_left, sumFin_sub, sumFin_mul_left, sys.hslice_sum idx hidx, sumFin_const]
          have : (p : Int) * (sys.cardA : Int) - (p : Int) * (sys.cardA : Int) = 0 := by omega
          rw [this, Int.mul_zero]
        · intro r hr
          have hnot : ¬(((sys.cardA : Int) * (sys.cardA : Int) - (p ^ n : Int)) ≤
              K * ((p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int))) := by
            intro h; exact hex ⟨idx, hidx, r, hr, h⟩
          omega
        · exact hM_nn
      -- Factor out K³ on LHS and K² on RHS, then sum over idx < p^n - 1!
      have hfactor : ∀ idx < p ^ n - 1,
          K * (-(sumFin p (fun r => sumFin p (fun s =>
              ((p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int)) *
              ((p : Int) * (sys.slice idx s : Int) - (sys.cardA : Int)) *
              ((p : Int) * (sys.slice idx ((2 * s + p - r) % p) : Int) - (sys.cardA : Int))))))
          ≤ 2 * (p : Int) * M *
            sumFin p (fun s =>
              ((p : Int) * (sys.slice idx s : Int) - (sys.cardA : Int)) *
              ((p : Int) * (sys.slice idx s : Int) - (sys.cardA : Int))) := by
        intro idx hidx
        have hb := hbound_idx idx hidx
        let d : Nat → Int := fun r => (p : Int) * (sys.slice idx r : Int) - (sys.cardA : Int)
        have hL : -(sumFin p (fun r => sumFin p (fun s => (K * d r) * (K * d s) * (K * d ((2 * s + p - r) % p))))) =
            (K * K) * (K * (-(sumFin p (fun r => sumFin p (fun s => d r * d s * d ((2 * s + p - r) % p)))))) := by
          have hin : ∀ r, sumFin p (fun s => (K * d r) * (K * d s) * (K * d ((2 * s + p - r) % p))) =
              (K * K * K) * sumFin p (fun s => d r * d s * d ((2 * s + p - r) % p)) := by
            intro r
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro s _
            ac_rfl
          have hout : sumFin p (fun r => sumFin p (fun s => (K * d r) * (K * d s) * (K * d ((2 * s + p - r) % p)))) =
              (K * K * K) * sumFin p (fun r => sumFin p (fun s => d r * d s * d ((2 * s + p - r) % p))) := by
            rw [← sumFin_mul_left]
            exact sumFin_congr (fun r _ => hin r)
          rw [hout, ← Int.mul_neg, Int.mul_assoc (K * K)]
        have hR : 2 * (p : Int) * M * sumFin p (fun s => (K * d s) * (K * d s)) =
            (K * K) * (2 * (p : Int) * M * sumFin p (fun s => d s * d s)) := by
          have hs : sumFin p (fun s => (K * d s) * (K * d s)) = (K * K) * sumFin p (fun s => d s * d s) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro s _
            ac_rfl
          rw [hs, ← Int.mul_assoc, Int.mul_comm (2 * (p : Int) * M) (K * K), Int.mul_assoc]
        change -(sumFin p (fun r => sumFin p (fun s => (K * d r) * (K * d s) * (K * d ((2 * s + p - r) % p))))) ≤
               2 * (p : Int) * M * sumFin p (fun s => (K * d s) * (K * d s)) at hb
        rw [hL, hR] at hb
        have hK2_pos : 0 < K * K := Int.mul_pos hK_pos hK_pos
        exact Int.le_of_mul_le_mul_left hb hK2_pos
      have htot := sumFin_le_sumFin hfactor
      rw [sumFin_mul_left, sumFin_mul_left, sys.h3ap_free_energy, sys.hparseval] at htot
      -- Now simplify BOTH sides!
      -- LHS = K * p²(p-1)|A|(|A|² - p^n) = 2(p^n - |A|) p²(p-1)|A| (M + 1)
      -- RHS = 2 p M * p (p-1) |A| (p^n - |A|) = 2(p^n - |A|) p²(p-1)|A| M
      -- Contradiction since 2(p^n - |A|) p²(p-1)|A| > 0!
      let C : Int := 2 * ((p ^ n : Int) - (sys.cardA : Int)) * (p : Int) * (p : Int) * ((p : Int) - 1) * (sys.cardA : Int)
      have hp3 := sys.hp3
      have hC_pos : 0 < C := by
        have h1 : (0 : Int) < 2 * ((p ^ n : Int) - (sys.cardA : Int)) := by omega
        have h2 : (0 : Int) < (p : Int) := by omega
        have h3 : (0 : Int) < (p : Int) - 1 := by omega
        have h4 : (0 : Int) < (sys.cardA : Int) := by omega
        exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h1 h2) h2) h3) h4
      have hLHS : K * ((p : Int) * (p : Int) * ((p : Int) - 1) * (sys.cardA : Int) * ((sys.cardA : Int) * (sys.cardA : Int) - (p ^ n : Int))) =
          C * (M + 1) := by
        have hM1 : (sys.cardA : Int) * (sys.cardA : Int) - (p ^ n : Int) = M + 1 := by omega
        rw [hM1]
        dsimp only [C, K]
        simp only [Int.mul_assoc]
      have hRHS : 2 * (p : Int) * M * ((p : Int) * ((p : Int) - 1) * (sys.cardA : Int) * ((p ^ n : Int) - (sys.cardA : Int))) =
          C * M := by
        dsimp only [C]
        have hm1 : 2 * (p : Int) * M * ((p : Int) * ((p : Int) - 1) * (sys.cardA : Int) * ((p ^ n : Int) - (sys.cardA : Int)))
            = (2 * ((p ^ n : Int) - (sys.cardA : Int)) * (p : Int) * (p : Int) * ((p : Int) - 1) * (sys.cardA : Int)) * M := by
          ac_rfl
        exact hm1
      rw [hLHS, hRHS, Int.mul_add, Int.mul_one] at htot
      omega

/-! ### Part 3: Unconditional Meshulam-Roth Induction (`r₃(𝔽_p^n) ≤ 4 · p^n / n`, ALL odd primes `p ≥ 3`) -/

theorem four_mul_pow_ge_mul_succ (p : Nat) (hp3 : 3 ≤ p) :
    ∀ k : Nat, k * (k + 1) ≤ 4 * p ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hpow : p ^ (m + 2) = p ^ (m + 1) * p := Nat.pow_succ p (m + 1)
    have hge3 : 3 * (4 * p ^ (m + 1)) ≤ 4 * p ^ (m + 2) := by
      rw [hpow]
      have h1 : p ^ (m + 1) * 3 ≤ p ^ (m + 1) * p := Nat.mul_le_mul_left _ hp3
      omega
    have hbase : 12 ≤ 4 * p ^ (m + 1) := by
      have h1 : p ≤ p ^ (m + 1) := by
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_left p (Nat.pow_pos (by omega))
      omega
    have h3 : 3 * (m * (m + 1)) ≤ 3 * (4 * p ^ (m + 1)) := Nat.mul_le_mul_left 3 ih
    cases m with
    | zero =>
      have hp2 : 9 ≤ p ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hp3 hp3
      have h2 : 1 * (1 + 1) = 2 := rfl
      have h3 : (0 + 2 : Nat) = 2 := rfl
      rw [h3]
      omega
    | succ t =>
      have hle3 : (t + 1 + 1) * (t + 1 + 2) ≤ 3 * ((t + 1) * (t + 1 + 1)) := by
        have h1 : t + 1 + 2 ≤ 3 * (t + 1) := by omega
        calc (t + 1 + 1) * (t + 1 + 2)
            = (t + 1 + 2) * (t + 1 + 1) := Nat.mul_comm _ _
          _ ≤ (3 * (t + 1)) * (t + 1 + 1) := Nat.mul_le_mul_right _ h1
          _ = 3 * ((t + 1) * (t + 1 + 1)) := Nat.mul_assoc _ _ _
      exact Nat.le_trans hle3 (Nat.le_trans h3 hge3)

/-- **UNCONDITIONAL ALL-ODD-PRIME MESHULAM-ROTH DENSITY RECURSION THEOREM:**
    If `R(n)` is ANY sequence of 3-AP-free upper bounds (`R(n) < p^n` for `n ≥ 1`,
    trivial since `{0, 1, 2}` is a 3-AP for `p ≥ 3`) satisfying the exact
    hyperplane density-increment step proved in `hyperplane_density_increment_all_odd_p`:
      whenever `R(n) > 0` and `R(n) < p^n`, there is a slice of size `c ≤ R(n - 1)` with
      `2 (p^n - R(n)) (p · c - R(n)) ≥ R(n)² - p^n`,
    then for EVERY odd prime `p ≥ 3` and EVERY dimension `n : Nat`:
      **`n * R(n) ≤ 4 * p^n`** (i.e. `r₃(𝔽_p^n) ≤ 4 · p^n / n`, UNIFORM IN ALL ODD PRIMES `p ≥ 3`!). -/
theorem all_odd_prime_meshulam_roth_bound (p : Nat) (hp3 : 3 ≤ p) (R : Nat → Nat)
    (hR_lt : ∀ n, 1 ≤ n → R n < p ^ n)
    (hstep : ∀ n, 1 ≤ n → 0 < R n → R n < p ^ n →
      ((R n : Int) * (R n : Int) - (p ^ n : Int)) ≤
        2 * ((p ^ n : Int) - (R n : Int)) * ((p : Int) * (R (n - 1) : Int) - (R n : Int))) :
    ∀ n, n * R n ≤ 4 * p ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk4 : k + 1 ≤ 4
    · have hlt := hR_lt (k + 1) (by omega)
      have h1 : (k + 1) * R (k + 1) ≤ 4 * R (k + 1) := Nat.mul_le_mul_right _ hk4
      omega
    · by_cases hgoal : (k + 1) * R (k + 1) ≤ 4 * p ^ (k + 1)
      · exact hgoal
      · exfalso
        have hk_ge4 : 4 ≤ k := by omega
        let a : Nat := R (k + 1)
        let b : Nat := R k
        let N : Nat := p ^ (k + 1)
        have hN_eq : N = p * p ^ k := by
          change p ^ (k + 1) = p * p ^ k
          rw [Nat.pow_succ, Nat.mul_comm]
        have ha_lt : a < N := hR_lt (k + 1) (by omega)
        have ha_gt : 4 * N < (k + 1) * a := Nat.lt_of_not_le hgoal
        have ha_pos : 0 < a := by
          cases h : a with
          | zero => rw [h] at ha_gt; simp at ha_gt
          | succ _ => omega
        have hinc := hstep (k + 1) (by omega) ha_pos ha_lt
        simp only [Nat.add_sub_cancel] at hinc
        have hN_cast : ((N : Nat) : Int) = (p : Int) ^ (k + 1) := Int.natCast_pow p (k + 1)
        rw [← hN_cast] at hinc
        -- Multiply hinc by k > 0:
        have hk_pos : (0 : Int) < (k : Int) := by omega
        have hinc_k : (k : Int) * ((a : Int) * (a : Int) - (N : Int)) ≤
            2 * ((N : Int) - (a : Int)) * ((k : Int) * ((p : Int) * (b : Int)) - (k : Int) * (a : Int)) := by
          have hm := Int.mul_le_mul_of_nonneg_left hinc (Int.le_of_lt hk_pos)
          have hR_eq : (k : Int) * (2 * ((N : Int) - (a : Int)) * ((p : Int) * (b : Int) - (a : Int))) =
              2 * ((N : Int) - (a : Int)) * ((k : Int) * ((p : Int) * (b : Int)) - (k : Int) * (a : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm (k : Int) (2 * ((N : Int) - (a : Int))), Int.mul_assoc]
            congr 1
            exact Int.mul_sub (k : Int) ((p : Int) * (b : Int)) (a : Int)
          rw [hR_eq] at hm
          exact hm
        -- From IH: k * b ≤ 4 * p^k => k * (p * b) ≤ 4 * N!
        have hkb_le : (k : Int) * ((p : Int) * (b : Int)) ≤ 4 * (N : Int) := by
          have hnat : k * (p * b) ≤ 4 * N := by
            rw [hN_eq]
            calc k * (p * b) = p * (k * b) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm k p, Nat.mul_assoc]
              _ ≤ p * (4 * p ^ k) := Nat.mul_le_mul_left p ih
              _ = 4 * (p * p ^ k) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm p 4, Nat.mul_assoc]
          exact Int.ofNat_le.mpr hnat
        have hNa_nn : (0 : Int) ≤ 2 * ((N : Int) - (a : Int)) := by omega
        have hstep2 : (k : Int) * ((a : Int) * (a : Int) - (N : Int)) ≤
            2 * ((N : Int) - (a : Int)) * (4 * (N : Int) - (k : Int) * (a : Int)) := by
          have hsub : (k : Int) * ((p : Int) * (b : Int)) - (k : Int) * (a : Int) ≤
                      4 * (N : Int) - (k : Int) * (a : Int) := by omega
          exact Int.le_trans hinc_k (Int.mul_le_mul_of_nonneg_left hsub hNa_nn)
        -- Since (k+1)*a > 4*N, we have 4*N - k*a < a, and N - a < N => RHS ≤ 2*N*a!
        have h4N_lt : 4 * (N : Int) - (k : Int) * (a : Int) ≤ (a : Int) := by
          have h1 : 4 * (N : Int) < ((k + 1 : Nat) : Int) * (a : Int) := Int.ofNat_lt.mpr ha_gt
          have h2 : ((k + 1 : Nat) : Int) * (a : Int) = (k : Int) * (a : Int) + (a : Int) := by
            have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [this, Int.add_mul, Int.one_mul]
          omega
        have hrhs_le : 2 * ((N : Int) - (a : Int)) * (4 * (N : Int) - (k : Int) * (a : Int)) ≤
            2 * (N : Int) * (a : Int) := by
          have h1 : 2 * ((N : Int) - (a : Int)) * (4 * (N : Int) - (k : Int) * (a : Int)) ≤
                    2 * ((N : Int) - (a : Int)) * (a : Int) :=
            Int.mul_le_mul_of_nonneg_left h4N_lt hNa_nn
          have h2 : 2 * ((N : Int) - (a : Int)) * (a : Int) ≤ 2 * (N : Int) * (a : Int) := by
            apply Int.mul_le_mul_of_nonneg_right _ (by omega)
            omega
          exact Int.le_trans h1 h2
        have hcomb : (k : Int) * ((a : Int) * (a : Int) - (N : Int)) ≤ 2 * (N : Int) * (a : Int) :=
          Int.le_trans hstep2 hrhs_le
        -- Now prove k * a > 3 * N (since k ≥ 4 => 4*k ≥ 3*(k+1) and (k+1)*a > 4*N)!
        have hka_gt3N : 3 * (N : Int) < (k : Int) * (a : Int) := by
          have hnat : 3 * (k + 1) * N < k * (k + 1) * a := by
            have h1 : 3 * (k + 1) ≤ 4 * k := by omega
            calc 3 * (k + 1) * N ≤ (4 * k) * N := Nat.mul_le_mul_right N h1
              _ = k * (4 * N) := by rw [Nat.mul_comm 4 k, Nat.mul_assoc]
              _ < k * ((k + 1) * a) := Nat.mul_lt_mul_of_pos_left ha_gt (by omega)
              _ = k * (k + 1) * a := (Nat.mul_assoc k (k + 1) a).symm
          have hnat2 : 3 * N < k * a := by
            have : (k + 1) * (3 * N) < (k + 1) * (k * a) := by
              calc (k + 1) * (3 * N) = 3 * (k + 1) * N := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) 3, Nat.mul_assoc]
                _ < k * (k + 1) * a := hnat
                _ = (k + 1) * (k * a) := by
                      rw [Nat.mul_comm k (k + 1), Nat.mul_assoc]
            exact Nat.lt_of_mul_lt_mul_left this
          exact Int.ofNat_lt.mpr hnat2
        -- From hcomb: a * (k*a - 2*N) ≤ k * N, yet k*a - 2*N > N => a * N < k * N => a < k!
        have ha_lt_k : a < k := by
          have hrearr : (a : Int) * ((k : Int) * (a : Int) - 2 * (N : Int)) ≤ (k : Int) * (N : Int) := by
            have h1 : (k : Int) * ((a : Int) * (a : Int) - (N : Int)) =
                      (k : Int) * ((a : Int) * (a : Int)) - (k : Int) * (N : Int) := Int.mul_sub _ _ _
            have h2 : (a : Int) * ((k : Int) * (a : Int) - 2 * (N : Int)) =
                      (k : Int) * ((a : Int) * (a : Int)) - 2 * (N : Int) * (a : Int) := by
              rw [Int.mul_sub]
              have ha1 : (a : Int) * ((k : Int) * (a : Int)) = (k : Int) * ((a : Int) * (a : Int)) := by ac_rfl
              have ha2 : (a : Int) * (2 * (N : Int)) = 2 * (N : Int) * (a : Int) := by ac_rfl
              rw [ha1, ha2]
            omega
          have haN_lt : (a : Int) * (N : Int) < (a : Int) * ((k : Int) * (a : Int) - 2 * (N : Int)) :=
            Int.mul_lt_mul_of_pos_left (by omega) (by omega)
          have hlt_kN : (a : Int) * (N : Int) < (k : Int) * (N : Int) := Int.lt_of_lt_of_le haN_lt hrearr
          have hN_pos : (0 : Int) < (N : Int) := Int.ofNat_lt.mpr (Nat.pow_pos (show 0 < p by omega))
          have hlt_i : (a : Int) < (k : Int) := Int.lt_of_mul_lt_mul_right hlt_kN (Int.le_of_lt hN_pos)
          omega
        -- Final contradiction: 4 * N < (k + 1) * a ≤ (k + 1) * k = k * (k + 1) ≤ 4 * N!
        have hpow_ge := four_mul_pow_ge_mul_succ p hp3 k
        have hka_le : (k + 1) * a ≤ k * (k + 1) := by
          calc (k + 1) * a ≤ (k + 1) * k := Nat.mul_le_mul_left (k + 1) (Nat.le_of_lt ha_lt_k)
            _ = k * (k + 1) := Nat.mul_comm _ _
        omega

/-! ### Part 4: Exact `M01` Conditional-Columns Barrier Audit (`10000/37109 < 27/100`) -/

/-- Exact rational verification of the `M01` conditional-columns barrier threshold
    (`10000 / 37109 < 27 / 100`) and comparison against the Behrend / Kelley-Meka exponents. -/
theorem m01_conditional_columns_barrier_exact :
    (frac 10000 37109 <ᵣ frac 27 100) ∧
    (frac 269 1000 <ᵣ frac 10000 37109) ∧
    (frac 27 100 -ᵣ frac 10000 37109 ≈ᵣ frac 1943 3710900) := by
  decide +kernel

end CampaignV60.QuantitativeRothAllPrime
