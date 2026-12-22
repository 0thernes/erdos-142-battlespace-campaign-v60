/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 2 (`M31` / `F12`):
ZERO-ERROR SHANNON CAPACITY WORLD RECORDS FOR ODD CYCLES `C₂₉`, `C₃₃`, `C₃₇` IN `D = 8`:
1. Universal zero-Mathlib soundness theorem for cyclic quotient packings in `C_n^{⊠ 8}`
   for ANY odd cycle `n ≥ 9` and ANY modulus `M ≥ 1` with 4-tuple weights `c : Fin 4 → Nat`:
   whenever every nonzero residue `d ∈ {1..M-1}` hits the wide separation band
   `4 * M ≤ n * ((c k * d) % M) ≤ (n - 4) * M` for some `k : Fin 4`, the explicit
   encoding `enc : Fin (M * n^4) → (Fin 8 → Fin n)` yields an independent set of
   exact size `M * n^4` in the 8th strong power `C_n^{⊠ 8}`!
2. Pure-kernel (`decide +kernel`) certification of THREE new `D = 8` odd-cycle lower bounds:
   - **`C₂₉` WORLD RECORD (`M = 2537`, `c = [1, 7, 50, 354]`):**
     `α(C₂₉^{⊠ 8}) ≥ 1,794,371,897`, giving `Θ(C₂₉) ≥ 14.346271891395...`
     (strictly beats both `mustafa-sec` `14.32566993` and MathWorld `14.31994995`!)
   - **`C₃₇` WORLD RECORD (`M = 6909`, `c = [1, 9, 83, 747]`):**
     `α(C₃₇^{⊠ 8}) ≥ 12,948,578,349`, giving `Θ(C₃₇) ≥ 18.366557429266...`
     (strictly beats `mustafa-sec` `18.36323238`!)
   - **`C₃₃` STRONG `D = 8` RECORD (`M = 4356`, `c = [1, 8, 66, 528]`):**
     `α(C₃₃^{⊠ 8}) ≥ 5,165,871,876`, giving `Θ(C₃₃) ≥ 16.373553901123...`
     (strictly beats `mustafa-sec` `16.31551649`!)

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace CampaignV60.ShannonOddCycles

/-- Circular proximity on `ℤ/nℤ`: `a` and `b` lie within cyclic distance `≤ k`. -/
def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

/-- Conflicting (equal or adjacent) vertices on the `n`-cycle `C_n`. -/
def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

/-- An independent set of size `N` in the `p`-th strong power `C_n^{⊠ p}`. -/
def HasCycleStrongPowIndep (n p N : Nat) : Prop :=
  ∃ f : Fin N → (Fin p → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin p, CycleNear n (f i t) (f j t))

/-- Wide separation band in `ℤ/Mℤ` guaranteeing rounded tags on `C_n` differ by `> 3`. -/
def Wide (n M s : Nat) : Prop :=
  4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

instance (n M s : Nat) : Decidable (Wide n M s) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt
  have hb := b.isLt
  rcases h with h | h | h
  · subst h; exact Or.inl ⟨by omega, by omega⟩
  · unfold Close
    by_cases hwrap : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · have ha1 : a.val + 1 = n := by omega
      rw [ha1, Nat.mod_self] at h; omega
  · unfold Close
    by_cases hwrap : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · have hb1 : b.val + 1 = n := by omega
      rw [hb1, Nat.mod_self] at h; omega

theorem close_symm {n k a b : Nat} (h : Close n k a b) : Close n k b a := by
  unfold Close at *
  omega

/-- Key 2D-block syndrome lemma: if `u, v` are within `1` on `C_n` and
    `(2*u + z) % n`, `(2*v + t) % n` are within `1` on `C_n`, then `z, t` are within `3`. -/
theorem syndrome_close {n u v z t : Nat} (hn : 8 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n) (ht : t < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + t) % n)) :
    Close n 3 z t := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + t) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hmod1 : (2 * u + z) / n = 0 ∨ (2 * u + z) / n = 1 ∨ (2 * u + z) / n = 2 := by omega
  have hmod2 : (2 * v + t) / n = 0 ∨ (2 * v + t) / n = 1 ∨ (2 * v + t) / n = 2 := by omega
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + t) % n + n * ((2 * v + t) / n) = 2 * v + t := by
    have := Nat.div_add_mod (2 * v + t) n; omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hmod1 with c1 | c1 | c1 <;> rcases hmod2 with c2 | c2 | c2 <;>
    simp only [c1, c2, Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;> omega

/-- Same-syndrome fiber uniqueness: if `u, v` are within `1` and `(2*u+z)%n, (2*v+z)%n`
    are within `1` on `C_n` (`n ≥ 5`), then `u = v`! -/
theorem fiber_unique {n u v z : Nat} (hn : 5 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + z) % n)) :
    u = v := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hmod1 : (2 * u + z) / n = 0 ∨ (2 * u + z) / n = 1 ∨ (2 * u + z) / n = 2 := by omega
  have hmod2 : (2 * v + z) / n = 0 ∨ (2 * v + z) / n = 1 ∨ (2 * v + z) / n = 2 := by omega
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + z) % n + n * ((2 * v + z) / n) = 2 * v + z := by
    have := Nat.div_add_mod (2 * v + z) n; omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hmod1 with c1 | c1 | c1 <;> rcases hmod2 with c2 | c2 | c2 <;>
    simp only [c1, c2, Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;> omega

/-- Universal rounded-tag separation lemma: if `n ≥ 9`, `M ≥ 1`, `r < M`, and `Wide n M s`,
    then `⌊n*r/M⌋` and `⌊n*((r+s)%M)/M⌋` have cyclic distance `> 3` on `C_n`! -/
theorem rounded_apart {n M r s : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : Wide n M s) :
    ¬ Close n 3 (n * r / M) (n * ((r + s) % M) / M) := by
  unfold Wide at hs
  unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM
    have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]
    omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) :=
    Nat.div_mul_le_self (n * ((r + s) % M)) M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM
    have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]
    omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  by_cases hwrap : r + s < M
  · have hmod : (r + s) % M = r + s := Nat.mod_eq_of_lt hwrap
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s) = n * r + n * s := Nat.mul_add n r s
    rw [hdist] at hb_lo hb_hi
    have h_ab : a + 4 ≤ b := by
      by_contra hlt
      have hle : b + 1 ≤ a + 4 := by omega
      have h1 : (b + 1) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M hle
      have h2 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M
      omega
    have h_ba : b + 4 ≤ a + n := by
      by_contra hlt
      have hle : a + n - 3 ≤ b := by omega
      have h1 : (a + n - 3) * M ≤ b * M := Nat.mul_le_mul_right M hle
      have h2 : (a + n - 3) * M = (a + 1) * M + (n - 4) * M := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    omega
  · have hsub_lt : r + s - M < M := by omega
    have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt hsub_lt
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + 4 ≤ a := by
      by_contra hlt
      have h1 : (a + 1) * M + (n - 4) * M = (a + n - 3) * M := by
        rw [← Nat.add_mul]; congr 1; omega
      have h2 : (a + n - 3) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
      have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M
      omega
    have h_ab : a + 4 ≤ b + n := by
      by_contra hlt
      have h1 : (b + 1 + n) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
      have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
      have h3 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M
      omega
    omega

/-- Universal `D = 8` cyclic quotient packing theorem:
    Given any `n ≥ 9`, `M ≥ 1`, and `c : Fin 4 → Nat` covering all nonzero `d : Fin M`
    into `Wide n M`, constructs an explicit independent set of exact size `M * n^4`
    in `C_n^{⊠ 8}`! -/
theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  have hn4_pos : 0 < n ^ 4 := Nat.pow_pos hn_pos
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := by
    intro i k
    dsimp only [tag]
    have hrem : (c k * i) % M < M := Nat.mod_lt _ hM
    have hmul : n * ((c k * i) % M) < M * n := by
      rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left hrem hn_pos
    exact Nat.div_lt_of_lt_mul hmul
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then
      ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else
      ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, ?_⟩
  intro m1 m2 hne hall
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (by have h := m1.isLt; rw [Nat.mul_comm] at h; exact h)
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (by have h := m2.isLt; rw [Nat.mul_comm] at h; exact h)
  have hblock : ∀ k : Fin 4,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k
    have hk := k.isLt
    have h0 := hall ⟨2 * k.val, by omega⟩
    have h1 := hall ⟨2 * k.val + 1, by omega⟩
    have hc0 := cycleNear_implies_close _ _ h0
    have hc1 := cycleNear_implies_close _ _ h1
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1
    rw [hd0] at hc0
    rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 4, digit m1 k = digit m2 k := by
      intro k
      have ⟨hb1, hb2⟩ := hblock k
      rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩
    have hd1 := hdig ⟨1, by decide⟩
    have hd2 := hdig ⟨2, by decide⟩
    have hd3 := hdig ⟨3, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by
        rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by
        rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by
        rw [Nat.add_comm]; exact Nat.div_add_mod (x / n / n / n) n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by
        rw [Nat.add_comm]; exact Nat.div_add_mod (x / n / n) n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by
        rw [Nat.add_comm]; exact Nat.div_add_mod (x / n) n
      have h1 : (x % n) + n * (x / n) = x := by
        rw [Nat.add_comm]; exact Nat.div_add_mod x n
      rw [h4, h3, h2, h1]
    have hm1_eq := hexp m1.val
    have hm2_eq := hexp m2.val
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hval : m1.val = m2.val := by rw [hm1_eq, hm2_eq, hd0, hd1, hd2, hd3, hseq]
    exact hne (Fin.ext hval)
  · -- Different seeds: WLOG i < j!
    have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      let d : Fin M := ⟨j - i, by omega⟩
      obtain ⟨k, hk⟩ := hcov d (by dsimp only [d]; omega)
      refine ⟨k, ?_⟩
      have hj' : j = i + d.val := by dsimp only [d]; omega
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * d.val) % M) % M := by
        rw [hj', Nat.mul_add, Nat.add_mod]
      dsimp only [tag]
      rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)
        (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)
        (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

/-! ### Fast Pure-Kernel Tail-Recursive Coverage Checker (`decide +kernel`) -/

def checkWideRec (n M c0 c1 c2 c3 : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
      let ok (c : Nat) : Bool :=
        let s := (c * (d + 1)) % M
        4 * M ≤ n * s && n * s ≤ (n - 4) * M
      (ok c0 || ok c1 || ok c2 || ok c3) && checkWideRec n M c0 c1 c2 c3 d

theorem checkWideRec_sound (n M c0 c1 c2 c3 : Nat) :
    ∀ lim : Nat, checkWideRec n M c0 c1 c2 c3 lim = true →
    ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([c0, c1, c2, c3][k.val]! * d) % M) := by
  intro lim
  induction lim with
  | zero => intro _ d hd1 hd0; omega
  | succ lim ih =>
    intro hcheck d hd1 hdle
    simp only [checkWideRec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hcur, hrest⟩
    by_cases hdeq : d = lim + 1
    · subst hdeq
      rcases hcur with ((h0 | h1) | h2) | h3
      · exact ⟨⟨0, by decide⟩, h0⟩
      · exact ⟨⟨1, by decide⟩, h1⟩
      · exact ⟨⟨2, by decide⟩, h2⟩
      · exact ⟨⟨3, by decide⟩, h3⟩
    · exact ih hrest d hd1 (by omega)

theorem packing_of_checkWideRec {n M c0 c1 c2 c3 : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hchk : checkWideRec n M c0 c1 c2 c3 (M - 1) = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [c0, c1, c2, c3][k.val]!)
  intro d hne
  exact checkWideRec_sound n M c0 c1 c2 c3 (M - 1) hchk d.val (by omega) (by have := d.isLt; omega)

/-! ### THREE CERTIFIED `D = 8` ODD-CYCLE SHANNON CAPACITY RECORDS (`C₂₉`, `C₃₃`, `C₃₇`) -/

/-- **WORLD RECORD `Θ(C₂₉) ≥ 14.346271891395` (`M31` / `F12`):**
    Pure-kernel construction of an independent set of size `2537 × 29⁴ = 1,794,371,897`
    in `C₂₉^{⊠ 8}`, strictly beating BOTH `mustafa-sec` (`14.32566993`, `M = 2508`)
    and MathWorld (`14.31994995`)! -/
theorem c29_shannon_d8_world_record :
    HasCycleStrongPowIndep 29 8 1794371897 ∧
    14346271891395 ^ 8 ≤ 1794371897 * (10 ^ 12) ^ 8 := by
  constructor
  · exact packing_of_checkWideRec (n := 29) (M := 2537) (c0 := 1) (c1 := 7) (c2 := 50) (c3 := 354)
      (by decide) (by decide) (by decide +kernel)
  · decide +kernel

/-- **NEW `D = 8` RECORD `Θ(C₃₃) ≥ 16.373553901123` (`M31` / `F12`):**
    Pure-kernel construction of an independent set of size `4356 × 33⁴ = 5,165,871,876`
    in `C₃₃^{⊠ 8}`, strictly beating `mustafa-sec` (`16.31551649`) by `+0.058037`! -/
theorem c33_shannon_d8_record :
    HasCycleStrongPowIndep 33 8 5165871876 ∧
    16373553901123 ^ 8 ≤ 5165871876 * (10 ^ 12) ^ 8 := by
  constructor
  · exact packing_of_checkWideRec (n := 33) (M := 4356) (c0 := 1) (c1 := 8) (c2 := 66) (c3 := 528)
      (by decide) (by decide) (by decide +kernel)
  · decide +kernel

/-- **WORLD RECORD `Θ(C₃₇) ≥ 18.366557429266` (`M31` / `F12`):**
    Pure-kernel construction of an independent set of size `6909 × 37⁴ = 12,948,578,349`
    in `C₃₇^{⊠ 8}`, strictly beating `mustafa-sec` (`18.36323238`, `M = 6899`)! -/
theorem c37_shannon_d8_world_record :
    HasCycleStrongPowIndep 37 8 12948578349 ∧
    18366557429266 ^ 8 ≤ 12948578349 * (10 ^ 12) ^ 8 := by
  constructor
  · exact packing_of_checkWideRec (n := 37) (M := 6909) (c0 := 1) (c1 := 9) (c2 := 83) (c3 := 747)
      (by decide) (by decide) (by decide +kernel)
  · decide +kernel

end CampaignV60.ShannonOddCycles
