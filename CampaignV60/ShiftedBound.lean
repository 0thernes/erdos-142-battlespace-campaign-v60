/-
SPDX-License-Identifier: Apache-2.0

A shifted bound for the same density-increment recurrence. Keeping the
factor N-a in the last comparison gives an extra a² of slack.
-/
import CampaignV60.RawMoments

namespace CampaignV60.ShiftedBound

private theorem grow (k : Nat) (hk : 2 ≤ k) :
    (k+1)*(k+2)*(k+2) ≤ 3*(k*(k+1)*(k+1)) := by
  have ht : k*3 ≤ k*(k+1) := Nat.mul_le_mul_left k (by omega)
  have h : (k+2)*(k+2) ≤ 3*(k*(k+1)) := by
    have he : (k+2)*(k+2) = k*(k+1) + 3*k + 4 := by grind
    omega
  calc
    _ = (k+1)*((k+2)*(k+2)) := Nat.mul_assoc _ _ _
    _ ≤ (k+1)*(3*(k*(k+1))) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private theorem large (p : Nat) (hp : 3 ≤ p) (n : Nat) :
    (n+4)*(n+5)*(n+5) ≤ 4*p^(n+3) := by
  induction n with
  | zero =>
    have h : 3*3*3 ≤ p*p*p := Nat.mul_le_mul (Nat.mul_le_mul hp hp) hp
    change 100 ≤ 4*p^3
    rw [show p^3 = p*p*p by grind]
    omega
  | succ n ih =>
    have h := grow (n+4) (by omega)
    calc
      _ ≤ 3*((n+4)*(n+5)*(n+5)) := h
      _ ≤ 3*(4*p^(n+3)) := Nat.mul_le_mul_left _ ih
      _ ≤ p*(4*p^(n+3)) := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [Nat.pow_succ p (n+3)]; ac_rfl

private def Enough (k N : Nat) : Prop :=
  k*(k+1)*(k+1) ≤ 4*N ∨ (k ≤ 2 ∧ 3 ≤ N ∧ N ≤ 4) ∨ (k ≤ 3 ∧ N = 9)

private theorem room (p : Nat) (hp : 3 ≤ p) (n k : Nat) (hn : 1 ≤ n) (hk : k ≤ n+1) :
    Enough k (p^n) := by
  have h : k*(k+1)*(k+1) ≤ (n+1)*(n+2)*(n+2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hk (by omega)) (by omega)
  unfold Enough
  match n with
  | 0 => omega
  | 1 =>
    rw [Nat.pow_one]
    omega
  | 2 =>
    by_cases hp3 : p = 3
    · subst p; exact Or.inr (Or.inr ⟨hk, rfl⟩)
    · have h4 : 4 ≤ p := by omega
      have hs : 4*4 ≤ p*p := Nat.mul_le_mul h4 h4
      rw [Nat.pow_two]
      omega
  | m+3 => exact Or.inl (Nat.le_trans h (large p hp m))

private theorem squeeze (k N a y : Nat) (ha : a < N) (hy : k*y ≤ 2*N)
    (hc : Enough k N)
    (hi : (a : Int)*a - N ≤ 2*((N : Int)-a)*((y : Int)-a)) :
    (k+1)*a ≤ 2*N := by
  by_cases h : (k+1)*a ≤ 2*N
  · exact h
  exfalso
  have hg : 2*(N : Int)+1 ≤ ((k : Int)+1)*a := by
    have hx := Int.ofNat_lt.mpr (Nat.lt_of_not_le h)
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add] at hx
    change 2*(N : Int) < ((k : Int)+1)*a at hx
    omega
  have hh : (k : Int)*y ≤ 2*(N : Int) := Int.ofNat_le.mpr hy
  have h1 : (k : Int)*((a : Int)*a-N) ≤
      2*((N : Int)-a)*((k : Int)*y-(k : Int)*a) := by
    have hm := Int.mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg k)
    apply Int.le_trans hm
    exact Int.le_of_eq (by grind)
  have h2 : (k : Int)*y-(k : Int)*a ≤ (a : Int) := by grind
  have h3 := Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (by omega))
  have h4 := Int.mul_le_mul_of_nonneg_right hg (Int.natCast_nonneg a)
  have hu : a*(a+1) ≤ k*N := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add]
    grind
  rcases hc with hbig | ⟨hk, hlo, hhi⟩ | ⟨hk, he⟩
  · have hn : 0 < N := by omega
    have hlt : 2*N < (k+1)*a := by omega
    have hv : a*a ≤ k*N := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ a)) hu
    have ht : 2*N*(2*N) < 2*N*(2*N) := by
      calc
        _ < (k+1)*a*((k+1)*a) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        _ = (k+1)*(k+1)*(a*a) := by ac_rfl
        _ ≤ (k+1)*(k+1)*(k*N) := Nat.mul_le_mul_left _ hv
        _ = k*(k+1)*(k+1)*N := by ac_rfl
        _ ≤ 4*N*N := Nat.mul_le_mul_right N hbig
        _ = _ := by grind
    omega
  · have ht := Nat.mul_le_mul_right a (show k+1 ≤ 3 by omega)
    have hb := Nat.mul_le_mul hk hhi
    have hlo3 : 3 ≤ a := by omega
    have hh3 := Nat.mul_le_mul hlo3 (show 4 ≤ a+1 by omega)
    omega
  · have ht := Nat.mul_le_mul_right a (show k+1 ≤ 4 by omega)
    have hb := Nat.mul_le_mul hk (show N ≤ 9 by omega)
    have hlo5 : 5 ≤ a := by omega
    have hh5 := Nat.mul_le_mul hlo5 (show 6 ≤ a+1 by omega)
    omega

/-- Exactly the positive-size recurrence used by the earlier induction. -/
def Increment (p : Nat) (R : Nat → Nat) : Prop :=
  ∀ n, 1 ≤ n → 0 < R n → R n < p ^ n →
    (R n : Int) * R n - (p : Int)^n ≤
      2 * ((p : Int)^n - R n) * ((p : Int) * R (n-1) - R n)

private theorem advance {p : Nat} (hp : 3 ≤ p) {R : Nat → Nat}
    (hs : ∀ n, 1 ≤ n → R n < p^n) (hi : Increment p R)
    (t k : Nat) (hk : k ≤ t+2) (hb : k*R t ≤ 2*p^t) :
    (k+1)*R (t+1) ≤ 2*p^(t+1) := by
  by_cases h : 0 < R (t+1)
  · have ha := hs (t+1) (by omega)
    have hc := hi (t+1) (by omega) h ha
    have hy : k*(p*R t) ≤ 2*p^(t+1) := by
      calc
        _ = p*(k*R t) := by ac_rfl
        _ ≤ p*(2*p^t) := Nat.mul_le_mul_left p hb
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    apply squeeze k (p^(t+1)) _ (p*R t) ha hy (room p hp (t+1) k (by omega) hk)
    rw [Int.natCast_pow, Int.natCast_mul]
    exact hc
  · rw [show R (t+1) = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _

/-- With no condition on R 0, every positive dimension admits the
    denominator n+1. The index t here is n-1. -/
theorem shifted_one (p : Nat) (hp : 3 ≤ p) (R : Nat → Nat)
    (hs : ∀ n, 1 ≤ n → R n < p^n) (hi : Increment p R) :
    ∀ t, (t+2)*R (t+1) ≤ 2*p^(t+1) := by
  intro t
  induction t with
  | zero => exact Nat.mul_le_mul_left 2 (Nat.le_of_lt (hs 1 (by decide)))
  | succ t ih => exact advance hp hs hi (t+1) (t+2) (by omega) ih

/-- The natural dimension-zero cap gives the denominator n+2. -/
theorem shifted_two (p : Nat) (hp : 3 ≤ p) (R : Nat → Nat)
    (h0 : R 0 ≤ 1) (hs : ∀ n, 1 ≤ n → R n < p^n) (hi : Increment p R) :
    ∀ n, (n+2)*R n ≤ 2*p^n := by
  intro n
  induction n with
  | zero => exact Nat.mul_le_mul_left 2 h0
  | succ t ih => exact advance hp hs hi t (t+2) (by omega) ih

open RawMoments QuantitativeRothAllPrime

theorem increment_of_counts (p : Nat) (hp : 3 ≤ p) (ho : p % 2 = 1) (R : Nat → Nat)
    (hc : ∀ n, 1 ≤ n → 0 < R n →
      ∃ t : Counts p n (R n), ∀ j < p^n - 1, ∀ r < p, t.c j r ≤ R (n-1)) :
    Increment p R := by
  intro n hn hpos hlt
  obtain ⟨t, ht⟩ := hc n hn hpos
  let s := toSystem hp hn ho (Nat.le_of_lt hlt) t
  obtain ⟨j, hj, r, hr, hi⟩ := hyperplane_density_increment_all_odd_p s hpos hlt
  have hl : (s.slice j r : Int) ≤ (R (n-1) : Int) := Int.ofNat_le.mpr (ht j hj r hr)
  have hm := Int.mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg p)
  have ha : (R n : Int) < (p : Int)^n := by
    rw [← Int.natCast_pow]
    exact Int.ofNat_lt.mpr hlt
  have hf : 0 ≤ 2*((p : Int)^n - R n) := by omega
  exact Int.le_trans hi (Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_right hm (R n : Int)) hf)

/-- The strengthened estimate with uncentred table inputs. The construction
    of such tables for all dimensions is a separate geometric argument. -/
theorem shifted_of_counts (p : Nat) (hp : 3 ≤ p) (ho : p % 2 = 1) (R : Nat → Nat)
    (h0 : R 0 ≤ 1) (hs : ∀ n, 1 ≤ n → R n < p^n)
    (hc : ∀ n, 1 ≤ n → 0 < R n →
      ∃ t : Counts p n (R n), ∀ j < p^n - 1, ∀ r < p, t.c j r ≤ R (n-1)) :
    ∀ n, (n+2)*R n ≤ 2*p^n :=
  shifted_two p hp R h0 hs (increment_of_counts p hp ho R hc)

/-- Numerator two does not admit a larger constant shift uniformly.
    This concerns the family in all dimensions, not its asymptotic optimum. -/
theorem shift_three_fails :
    ∃ R : Nat → Nat, R 0 = 1 ∧ (∀ n, 1 ≤ n → R n < 3^n) ∧ Increment 3 R ∧
      (1+2)*R 1 = 2*3^1 ∧ 2*3^1 < (1+3)*R 1 := by
  let R : Nat → Nat := fun n => if n = 0 then 1 else if n = 1 then 2 else 0
  refine ⟨R, rfl, ?_, ?_, rfl, by unfold R; decide +kernel⟩
  · intro n hn
    by_cases h : n = 1
    · subst n
      unfold R
      decide +kernel
    · have hr : R n = 0 := by simp [R, h, show n ≠ 0 by omega]
      rw [hr]
      exact Nat.pow_pos (by decide)
  · intro n hn hpos _
    by_cases h : n = 1
    · subst n
      unfold R
      decide +kernel
    · simp [R, h, show n ≠ 0 by omega] at hpos

end CampaignV60.ShiftedBound
