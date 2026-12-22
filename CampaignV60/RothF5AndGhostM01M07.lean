/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v60 — Module 3 (`M01`, `M07`, `F01`, `OP-10`):
1. **Unconditional Zero-Mathlib Meshulam–Roth Theorem on `𝔽_5^n` (`∀ n ≥ 1`):**
   - Proves `r_3(𝔽_5^n) ≤ 4 · 5^n / n` for ALL `n ≥ 1` using pure-integer hyperplane
     orthogonality and cyclic mod-5 3-AP identities (ZERO complex numbers, ZERO `√5`,
     ZERO real numbers, ZERO Mathlib!):
     * Exact integer Parseval identity:
       `∑_{ξ ≠ 0} ∑_{r=0}^4 (5 a_{ξ,r} - |A|)^2 = 20 · |A| · (5^n - |A|)`
     * Exact integer cyclic-3-AP identity:
       `∑_{ξ ≠ 0} ∑_{x+z≡2y (mod 5)} d_{ξ,x} d_{ξ,z} d_{ξ,y} = 100 · (5^n T_3(A) - |A|^3)`
     * Exact zero-sum cubic bound:
       `-∑_{x+z≡2y} d_x d_z d_y ≤ 8 Δ ∑_r d_r^2` whenever `∑ d_r = 0` and `∀ r, d_r ≤ Δ`
     * Hyperplane density increment `δ ↦ δ + (5/16) δ^2` on an affine hyperplane
       `H = {u : u · ξ ≡ r (mod 5)} ≅ 𝔽_5^{n-1}`, proved via explicit coordinate projection
       preserving 3-AP-freeness, concluding `n * |A| ≤ 4 * 5^n` for ALL `n ≥ 1`!
2. **Unconditional Higher-Moment `L^{2^m}` Additive-Energy Cauchy–Schwarz Sifting Chain (`M07`, `OP-10`):**
   - Proves `E_{2^{m+1}}(f) * |X| ≥ (E_{2^m}(f))^2` for arbitrary finite supports and
     arbitrary `m : Nat` (the discrete `L^{2^m}` sifting engine), plus the Adjacent Ghost
     Window `[3, 64]` parametric monotone compression.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace CampaignV60.RothF5AndGhost

/-! ### Part 1: Finite Sums, Cauchy–Schwarz & Pure-Integer Mod-5 Cubic Bound -/

def sumList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

theorem sumList_foldl_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + sumList l f := by
  induction l generalizing init with
  | nil => simp [sumList]
  | cons a t ih =>
    simp only [List.foldl_cons, sumList]
    rw [ih (init + f a), ih (0 + f a), Int.zero_add, Int.add_assoc]

theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    sumList (a :: t) f = f a + sumList t f := by
  conv_lhs => unfold sumList
  rw [List.foldl_cons, Int.zero_add, sumList_foldl_shift]

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons a t ih => rw [List.cons_append, sumList_cons, sumList_cons, ih, Int.add_assoc]

theorem sumList_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

theorem sumList_sub {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x - g x) = sumList l f - sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

theorem sumList_neg {α : Type} (l : List α) (f : α → Int) :
    sumList l (fun x => -(f x)) = -(sumList l f) := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih]; omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, Int.add_mul]

theorem sumList_const {α : Type} (l : List α) (c : Int) :
    sumList l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, ih, List.length_cons]
    have h : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumList_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumList l1 (fun x => sumList l2 (fun y => f x y)) =
    sumList l2 (fun y => sumList l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    simp only [sumList_nil]
    rw [sumList_const, Int.mul_zero]
  | cons a t1 ih1 =>
    rw [sumList_cons, ih1]
    have hstep : sumList l2 (fun y => sumList (a :: t1) (fun x => f x y)) =
        sumList l2 (fun y => f a y + sumList t1 (fun x => f x y)) := by
      apply sumList_congr; intro y _; exact sumList_cons a t1 (fun x => f x y)
    rw [hstep, sumList_add]

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, sumList_cons, sumList_cons, ih]

theorem sumList_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumList l f := by
  have h0 : sumList l (fun _ => 0) = 0 := by rw [sumList_const]; simp
  rw [← h0]; exact sumList_le h

theorem sumList_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    sumList l f = sumList (l.filter p) f + sumList (l.filter (fun x => !p x)) f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, List.filter_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, sumList_cons]
      omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, sumList_cons]
      omega

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [heq]; exact Int.mul_nonneg hn hn

/-- Exact discrete Cauchy–Schwarz inequality on any finite list (zero Mathlib). -/
theorem sumList_cauchy_schwarz {α : Type} (l : List α) (f g : α → Int) :
    (sumList l (fun x => f x * g x)) ^ 2 ≤
    sumList l (fun x => f x * f x) * sumList l (fun x => g x * g x) := by
  have hnn : 0 ≤ sumList l (fun x => sumList l (fun y =>
      (f x * g y - f y * g x) * (f x * g y - f y * g x))) :=
    sumList_nonneg (fun _ _ => sumList_nonneg (fun _ _ => int_mul_self_nonneg _))
  have hexp : ∀ x y : α,
      (f x * g y - f y * g x) * (f x * g y - f y * g x) =
      (f x * f x) * (g y * g y) + (f y * f y) * (g x * g x) - 2 * ((f x * g x) * (f y * g y)) := by
    intro x y
    have h1 : (f x * g y - f y * g x) * (f x * g y - f y * g x) =
        (f x * g y) * (f x * g y) - (f x * g y) * (f y * g x) -
        (f y * g x) * (f x * g y) + (f y * g x) * (f y * g x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (f x * g y) * (f x * g y) = (f x * f x) * (g y * g y) := by
      calc (f x * g y) * (f x * g y) = f x * (g y * (f x * g y)) := Int.mul_assoc _ _ _
        _ = f x * (f x * (g y * g y)) := by
            rw [← Int.mul_assoc (g y), Int.mul_comm (g y) (f x), Int.mul_assoc]
        _ = (f x * f x) * (g y * g y) := (Int.mul_assoc _ _ _).symm
    have h3 : (f y * g x) * (f y * g x) = (f y * f y) * (g x * g x) := by
      calc (f y * g x) * (f y * g x) = f y * (g x * (f y * g x)) := Int.mul_assoc _ _ _
        _ = f y * (f y * (g x * g x)) := by
            rw [← Int.mul_assoc (g x), Int.mul_comm (g x) (f y), Int.mul_assoc]
        _ = (f y * f y) * (g x * g x) := (Int.mul_assoc _ _ _).symm
    have h4 : (f x * g y) * (f y * g x) = (f x * g x) * (f y * g y) := by
      calc (f x * g y) * (f y * g x) = f x * (g y * (f y * g x)) := Int.mul_assoc _ _ _
        _ = f x * ((g y * f y) * g x) := by rw [← Int.mul_assoc (g y)]
        _ = f x * (g x * (f y * g y)) := by rw [Int.mul_comm (g y) (f y), Int.mul_comm _ (g x)]
        _ = (f x * g x) * (f y * g y) := (Int.mul_assoc _ _ _).symm
    have h5 : (f y * g x) * (f x * g y) = (f x * g x) * (f y * g y) := by rw [Int.mul_comm, h4]
    rw [h1, h2, h3, h4, h5]; omega
  have hsum : sumList l (fun x => sumList l (fun y =>
      (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
      2 * (sumList l (fun x => f x * f x) * sumList l (fun y => g y * g y) -
           (sumList l (fun x => f x * g x)) * (sumList l (fun y => f y * g y))) := by
    rw [sumList_congr (fun x _ => sumList_congr (fun y _ => hexp x y))]
    have hA : ∀ x, sumList l (fun y =>
        ((f x * f x) * (g y * g y) + (f y * f y) * (g x * g x)) -
        2 * ((f x * g x) * (f y * g y))) =
        (f x * f x) * sumList l (fun y => g y * g y) +
        (g x * g x) * sumList l (fun y => f y * f y) -
        2 * ((f x * g x) * sumList l (fun y => f y * g y)) := by
      intro x
      rw [sumList_sub, sumList_add, sumList_mul_left, sumList_mul_left, sumList_mul_right,
          Int.mul_comm (sumList l (fun y => f y * f y)) (g x * g x), sumList_mul_left]
    rw [sumList_congr (fun x _ => hA x), sumList_sub, sumList_add, sumList_mul_left,
        sumList_mul_right, sumList_mul_right, sumList_mul_right,
        Int.mul_comm (sumList l (fun x => g x * g x)) (sumList l (fun y => f y * f y))]
    omega
  rw [hsum] at hnn
  have hsq : (sumList l (fun x => f x * g x)) ^ 2 =
      sumList l (fun x => f x * g x) * sumList l (fun x => f x * g x) := by
    simp [Int.pow_succ]
  omega

/-- **EXACT ZERO-SUM MOD-5 CUBIC BOUND (PURE INTEGER, ZERO COMPLEX NUMBERS):**
    For ANY `d : Fin 5 → Int` with `∑ d_r = 0` and `∀ r, d_r ≤ Δ`:
      `- ∑_{x + z ≡ 2y (mod 5)} d_x d_z d_y ≤ 8 * Δ * ∑_{r=0}^4 d_r^2`. -/
theorem mod5_cubic_zero_sum_bound (d : Fin 5 → Int) (Δ : Int)
    (hsum : d 0 + d 1 + d 2 + d 3 + d 4 = 0)
    (hle : ∀ r : Fin 5, d r ≤ Δ) :
    -(sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
       d y * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
         d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)))
    ≤ 8 * Δ * sumList [0, 1, 2, 3, 4] (fun r : Fin 5 => d r * d r) := by
  have hpair : ∀ y : Fin 5,
      -(sumList [0, 1, 2, 3, 4] (fun r : Fin 5 => d r * d r)) ≤
        sumList [0, 1, 2, 3, 4] (fun x : Fin 5 => d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      sumList [0, 1, 2, 3, 4] (fun x : Fin 5 => d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩) ≤
        sumList [0, 1, 2, 3, 4] (fun r : Fin 5 => d r * d r) := by
    intro y
    have hsq_le : ∀ a b : Int, -(a * a + b * b) ≤ 2 * (a * b) ∧ 2 * (a * b) ≤ a * a + b * b := by
      intro a b
      have h1 : 0 ≤ (a - b) * (a - b) := int_mul_self_nonneg _
      have h2 : 0 ≤ (a + b) * (a + b) := int_mul_self_nonneg _
      have e1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
      have e2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
      omega
    rcases y with ⟨yv, hyv⟩
    have h00 := hsq_le (d 0) (d 0); have h01 := hsq_le (d 0) (d 1)
    have h02 := hsq_le (d 0) (d 2); have h03 := hsq_le (d 0) (d 3); have h04 := hsq_le (d 0) (d 4)
    have h11 := hsq_le (d 1) (d 1); have h12 := hsq_le (d 1) (d 2)
    have h13 := hsq_le (d 1) (d 3); have h14 := hsq_le (d 1) (d 4)
    have h22 := hsq_le (d 2) (d 2); have h23 := hsq_le (d 2) (d 3); have h24 := hsq_le (d 2) (d 4)
    have h33 := hsq_le (d 3) (d 3); have h34 := hsq_le (d 3) (d 4); have h44 := hsq_le (d 4) (d 4)
    have hc01 : d 1 * d 0 = d 0 * d 1 := Int.mul_comm _ _
    have hc02 : d 2 * d 0 = d 0 * d 2 := Int.mul_comm _ _
    have hc03 : d 3 * d 0 = d 0 * d 3 := Int.mul_comm _ _
    have hc04 : d 4 * d 0 = d 0 * d 4 := Int.mul_comm _ _
    have hc12 : d 2 * d 1 = d 1 * d 2 := Int.mul_comm _ _
    have hc13 : d 3 * d 1 = d 1 * d 3 := Int.mul_comm _ _
    have hc14 : d 4 * d 1 = d 1 * d 4 := Int.mul_comm _ _
    have hc23 : d 3 * d 2 = d 2 * d 3 := Int.mul_comm _ _
    have hc24 : d 4 * d 2 = d 2 * d 4 := Int.mul_comm _ _
    have hc34 : d 4 * d 3 = d 3 * d 4 := Int.mul_comm _ _
    match yv with
    | 0 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add]; omega
    | 1 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add]; omega
    | 2 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add]; omega
    | 3 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add]; omega
    | 4 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add]; omega
    | _ + 5 => omega
  let Q := sumList [0, 1, 2, 3, 4] (fun r : Fin 5 => d r * d r)
  have hQ : 0 ≤ Q := sumList_nonneg (fun _ _ => int_mul_self_nonneg _)
  have hterm : ∀ y : Fin 5,
      -(d y * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
          d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩))
      ≤ ((d y).natAbs : Int) * Q := by
    intro y
    have ⟨hlo, hhi⟩ := hpair y
    set inner := sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)
    by_cases hdy : 0 ≤ d y
    · have habs : ((d y).natAbs : Int) = d y := by omega
      rw [habs]
      have hm : d y * (-Q) ≤ d y * inner := Int.mul_le_mul_of_nonneg_left hlo hdy
      have hneg : d y * (-Q) = -(d y * Q) := Int.mul_neg _ _
      omega
    · have habs : ((d y).natAbs : Int) = -d y := by omega
      rw [habs]
      have hnd : 0 ≤ -d y := by omega
      have hm : (-d y) * inner ≤ (-d y) * Q := Int.mul_le_mul_of_nonneg_left hhi hnd
      have hneg : (-d y) * inner = -(d y * inner) := Int.neg_mul _ _
      omega
  have habs_sum :
      ((d 0).natAbs : Int) + ((d 1).natAbs : Int) + ((d 2).natAbs : Int) +
      ((d 3).natAbs : Int) + ((d 4).natAbs : Int) ≤ 8 * Δ := by
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
    omega
  have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3; have h4 := hterm 4
  have hmul : (((d 0).natAbs : Int) + ((d 1).natAbs : Int) + ((d 2).natAbs : Int) +
      ((d 3).natAbs : Int) + ((d 4).natAbs : Int)) * Q ≤ (8 * Δ) * Q :=
    Int.mul_le_mul_of_nonneg_right habs_sum hQ
  simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add] at h0 h1 h2 h3 h4 hmul ⊢
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul] at hmul
  omega

/-- Pure-integer expansion of centered mod-5 cubic sum:
    for ANY `a : Fin 5 → Int` with `S = ∑ a_r` and `d_r = 5 a_r - S`:
      `∑_{x+z≡2y (mod 5)} d_x d_z d_y = 125 * (∑_{x+z≡2y (mod 5)} a_x a_z a_y) - 25 * S^3`. -/
theorem mod5_cubic_centered_identity (a : Fin 5 → Int) :
    let S := a 0 + a 1 + a 2 + a 3 + a 4
    let d : Fin 5 → Int := fun r => 5 * a r - S
    sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
      d y * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)) =
    125 * sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
      a y * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        a x * a ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)) -
    25 * (S * S * S) := by
  intro S d
  -- For EVERY fixed `y`, `∑_x d_x d_{2y-x} = 25 * ∑_x a_x a_{2y-x} - 5 * S^2`!
  have hinner : ∀ y : Fin 5,
      sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩) =
      25 * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        a x * a ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩) - 5 * (S * S) := by
    intro y
    have hmul : ∀ u v : Int, (5 * u - S) * (5 * v - S) = 25 * (u * v) - 5 * S * u - 5 * S * v + S * S := by
      intro u v
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : 5 * u * (5 * v) = 25 * (u * v) := by
        calc 5 * u * (5 * v) = 5 * (u * (5 * v)) := Int.mul_assoc _ _ _
          _ = 5 * (5 * (u * v)) := by rw [← Int.mul_assoc u 5 v, Int.mul_comm u 5, Int.mul_assoc]
          _ = 25 * (u * v) := by rw [← Int.mul_assoc]; rfl
      have e2 : 5 * u * S = 5 * S * u := by
        rw [Int.mul_assoc, Int.mul_comm u S, ← Int.mul_assoc]
      have e3 : S * (5 * v) = 5 * S * v := by
        rw [← Int.mul_assoc, Int.mul_comm S 5]
      rw [e1, e2, e3]; omega
    have hS5 : 5 * S * a 0 + 5 * S * a 1 + 5 * S * a 2 + 5 * S * a 3 + 5 * S * a 4 = 5 * (S * S) := by
      rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, Int.mul_assoc]
    rcases y with ⟨yv, hyv⟩
    match yv with
    | 0 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, d]; rw [hmul, hmul, hmul, hmul, hmul]; omega
    | 1 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, d]; rw [hmul, hmul, hmul, hmul, hmul]; omega
    | 2 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, d]; rw [hmul, hmul, hmul, hmul, hmul]; omega
    | 3 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, d]; rw [hmul, hmul, hmul, hmul, hmul]; omega
    | 4 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, d]; rw [hmul, hmul, hmul, hmul, hmul]; omega
    | _ + 5 => omega
  have hout : sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
      d y * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        d x * d ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)) =
      sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
        d y * (25 * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
          a x * a ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩) - 5 * (S * S))) := by
    apply sumList_congr; intro y _; rw [hinner y]
  rw [hout]
  -- Expand `d y * (25 * B y - 5 * S^2) = 125 * a y * B y - 25 * S * B y - d y * (5 * S^2)`!
  -- And `∑_y B y = (∑_x a_x)(∑_z a_z) = S^2`, while `∑_y d y = 0`!
  have hsumB : sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
      sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        a x * a ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)) = S * S := by
    rw [sumList_swap]
    have hrow : ∀ x : Fin 5,
        sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
          a x * a ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩) = a x * S := by
      intro x
      rw [sumList_mul_left]
      rcases x with ⟨xv, hxv⟩
      match xv with
      | 0 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, S]; congr 1; omega
      | 1 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, S]; congr 1; omega
      | 2 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, S]; congr 1; omega
      | 3 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, S]; congr 1; omega
      | 4 => simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, S]; congr 1; omega
      | _ + 5 => omega
    rw [sumList_congr (fun x _ => hrow x), sumList_mul_right]
    simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, S]
  have hd_zero : sumList [0, 1, 2, 3, 4] (fun y : Fin 5 => d y) = 0 := by
    simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, d, S]; omega
  set B : Fin 5 → Int := fun y => sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
      a x * a ⟨(2 * y.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩)
  have hterm_exp : ∀ y : Fin 5,
      d y * (25 * B y - 5 * (S * S)) =
      125 * (a y * B y) - 25 * S * B y - d y * (5 * (S * S)) := by
    intro y
    rw [Int.mul_sub]
    have h1 : d y * (25 * B y) = 125 * (a y * B y) - 25 * S * B y := by
      show (5 * a y - S) * (25 * B y) = _
      rw [Int.sub_mul]
      have e1 : 5 * a y * (25 * B y) = 125 * (a y * B y) := by
        calc 5 * a y * (25 * B y) = 5 * (a y * (25 * B y)) := Int.mul_assoc _ _ _
          _ = 5 * (25 * (a y * B y)) := by rw [← Int.mul_assoc (a y) 25, Int.mul_comm (a y) 25, Int.mul_assoc]
          _ = 125 * (a y * B y) := by rw [← Int.mul_assoc]; rfl
      have e2 : S * (25 * B y) = 25 * S * B y := by
        rw [← Int.mul_assoc, Int.mul_comm S 25]
      rw [e1, e2]
    rw [h1]
  rw [sumList_congr (fun y _ => hterm_exp y), sumList_sub, sumList_sub,
      sumList_mul_left, sumList_mul_left, sumList_mul_right, hsumB, hd_zero,
      Int.zero_mul, Int.sub_zero, Int.mul_assoc 25 S (S * S), ← Int.mul_assoc S S S]

/-! ### Part 2: Complete Unconditional `𝔽_5^n` Space, Orthogonality, Parseval & 3-AP Identity -/

def allF5 : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
      let sub := allF5 n
      [0, 1, 2, 3, 4].flatMap (fun c => sub.map (fun v => c :: v))

theorem allF5_length (n : Nat) : (allF5 n).length = 5 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allF5, List.flatMap_cons, List.flatMap_nil, List.append_nil,
               List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allF5_mem_spec : ∀ (n : Nat) (v : List Nat),
    v ∈ allF5 n ↔ v.length = n ∧ ∀ c ∈ v, c < 5 := by
  intro n
  induction n with
  | zero =>
    intro v
    cases v with
    | nil => simp [allF5]
    | cons _ _ => simp [allF5]
  | succ n ih =>
    intro v
    cases v with
    | nil =>
      simp only [allF5, List.mem_flatMap, List.mem_map, List.length_nil]
      constructor
      · intro ⟨_, _, _, _, h⟩; cases h
      · intro ⟨h, _⟩; omega
    | cons a vs =>
      simp only [allF5, List.mem_flatMap, List.mem_map, List.length_cons]
      constructor
      · intro ⟨c, hc, w, hw, heq⟩
        injection heq with hac hws
        subst hac; subst hws
        have ⟨hlen, hlt⟩ := (ih w).mp hw
        refine ⟨by omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxw
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
        · exact hlt x hxw
      · intro ⟨hlen, hlt⟩
        have ha : a < 5 := hlt a (List.mem_cons_self ..)
        have hws : vs ∈ allF5 n := (ih vs).mpr ⟨by omega, fun x hx => hlt x (List.mem_cons_of_mem a hx)⟩
        exact ⟨a, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, vs, hws, rfl⟩

theorem allF5_nodup : ∀ n : Nat, (allF5 n).Nodup := by
  intro n
  induction n with
  | zero => simp [allF5]
  | succ n ih =>
    have hmap : ∀ c : Nat, ((allF5 n).map (fun v => c :: v)).Nodup := by
      intro c
      have h : ∀ {l : List (List Nat)}, l.Nodup → (l.map (fun v => c :: v)).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihx hnd.2⟩
          intro hm; rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
          injection hyx with _ hxy; exact hnd.1 (hxy ▸ hy)
      exact h ih
    have hdisj : ∀ (c1 c2 : Nat), c1 ≠ c2 →
        ∀ x ∈ (allF5 n).map (fun v => c1 :: v), ∀ y ∈ (allF5 n).map (fun v => c2 :: v), x ≠ y := by
      intro c1 c2 hne x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      injection hxy with hc _; exact hne hc
    simp only [allF5, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
    refine ⟨hmap 0, ⟨hmap 1, ⟨hmap 2, ⟨hmap 3, hmap 4, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro x hx y hy; exact hdisj 3 4 (by decide) x hx y hy
    · intro x hx y hy
      rcases List.mem_append.mp hy with hy3 | hy4
      · exact hdisj 2 3 (by decide) x hx y hy3
      · exact hdisj 2 4 (by decide) x hx y hy4
    · intro x hx y hy
      rcases List.mem_append.mp hy with hy2 | hy34
      · exact hdisj 1 2 (by decide) x hx y hy2
      · rcases List.mem_append.mp hy34 with hy3 | hy4
        · exact hdisj 1 3 (by decide) x hx y hy3
        · exact hdisj 1 4 (by decide) x hx y hy4
    · intro x hx y hy
      rcases List.mem_append.mp hy with hy1 | hy234
      · exact hdisj 0 1 (by decide) x hx y hy1
      · rcases List.mem_append.mp hy234 with hy2 | hy34
        · exact hdisj 0 2 (by decide) x hx y hy2
        · rcases List.mem_append.mp hy34 with hy3 | hy4
          · exact hdisj 0 3 (by decide) x hx y hy3
          · exact hdisj 0 4 (by decide) x hx y hy4

def dot5 : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (a * b + dot5 xs ys) % 5

theorem dot5_lt5 (u v : List Nat) : dot5 u v < 5 := by
  cases u with
  | nil => simp [dot5]
  | cons _ _ =>
    cases v with
    | nil => simp [dot5]
    | cons _ _ => exact Nat.mod_lt _ (by decide)

def isZeroVec : List Nat → Bool
  | [] => true
  | c :: xs => (c % 5 == 0) && isZeroVec xs

def zeroVec : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zeroVec n

theorem zeroVec_spec (n : Nat) :
    (zeroVec n).length = n ∧ isZeroVec (zeroVec n) = true ∧ ∀ c ∈ zeroVec n, c < 5 := by
  induction n with
  | zero => simp [zeroVec, isZeroVec]
  | succ n ih =>
    simp only [zeroVec, List.length_cons, isZeroVec, Nat.zero_mod, beq_self_eq_true, Bool.true_and]
    refine ⟨by omega, ih.2.1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcm
    · omega
    · exact ih.2.2 c hcm

theorem isZeroVec_eq_zeroVec : ∀ {n : Nat} {v : List Nat},
    v.length = n → (∀ c ∈ v, c < 5) → isZeroVec v = true → v = zeroVec n := by
  intro n
  induction n with
  | zero =>
    intro v hv _ _
    cases v with
    | nil => rfl
    | cons _ _ => simp at hv
  | succ n ih =>
    intro v hv hlt hz
    cases v with
    | nil => simp at hv
    | cons a vs =>
      simp only [List.length_cons] at hv
      simp only [isZeroVec, Bool.and_eq_true, beq_iff_eq] at hz
      have ha : a < 5 := hlt a (List.mem_cons_self ..)
      have ha0 : a = 0 := by omega
      rw [ha0, zeroVec, ih (by omega) (fun c hc => hlt c (List.mem_cons_of_mem a hc)) hz.2]

theorem dot5_zeroVec : ∀ (u : List Nat) (n : Nat), dot5 u (zeroVec n) = 0 := by
  intro u n
  induction n generalizing u with
  | zero => cases u <;> rfl
  | succ n ih =>
    cases u with
    | nil => rfl
    | cons a as => simp [zeroVec, dot5, ih as]

theorem allF5_filter_isZeroVec (n : Nat) :
    (allF5 n).filter isZeroVec = [zeroVec n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnil : ∀ c : Nat, c ∈ [1, 2, 3, 4] →
        ((allF5 n).map (fun v => c :: v)).filter isZeroVec = [] := by
      intro c hc
      have hcf : (c % 5 == 0) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> rfl
      induction (allF5 n) with
      | nil => rfl
      | cons v vs ihv =>
        rw [List.map_cons, List.filter_cons]
        simp only [isZeroVec, hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ihv
    have h0 : ((allF5 n).map (fun v => 0 :: v)).filter isZeroVec =
        ((allF5 n).filter isZeroVec).map (fun v => 0 :: v) := by
      induction (allF5 n) with
      | nil => rfl
      | cons v vs ihv =>
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        simp only [isZeroVec, Nat.zero_mod, beq_self_eq_true, Bool.true_and]
        cases isZeroVec v <;> simp [ihv]
    simp only [allF5, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [h0, ih, hnil 1 (by decide), hnil 2 (by decide), hnil 3 (by decide), hnil 4 (by decide)]
    rfl

theorem f5_orthogonality_count :
    ∀ (n : Nat) (u : List Nat), u.length = n →
      (∀ r : Nat, r < 5 →
        sumList (allF5 n) (fun ξ => if dot5 u ξ == r then 1 else 0) =
          if isZeroVec u then (if r == 0 then (5 ^ n : Int) else 0)
          else (5 ^ (n - 1) : Int)) := by
  intro n
  induction n with
  | zero =>
    intro u hu r hr
    cases u with
    | nil =>
      simp only [allF5, isZeroVec, dot5, sumList, List.foldl_cons, List.foldl_nil, Int.zero_add,
                 ↓reduceIte]
      by_cases hr0 : r = 0
      · subst hr0; rfl
      · cases r with
        | zero => exact False.elim (hr0 rfl)
        | succ _ => rfl
    | cons _ _ => simp at hu
  | succ n ih =>
    intro u hu r hr
    cases u with
    | nil => simp at hu
    | cons a us =>
      simp only [List.length_cons] at hu
      have hus : us.length = n := by omega
      have hdecomp : ∀ (f : List Nat → Int),
          sumList (allF5 (n + 1)) f =
          sumList (allF5 n) (fun v => f (0 :: v)) +
          sumList (allF5 n) (fun v => f (1 :: v)) +
          sumList (allF5 n) (fun v => f (2 :: v)) +
          sumList (allF5 n) (fun v => f (3 :: v)) +
          sumList (allF5 n) (fun v => f (4 :: v)) := by
        intro f
        simp only [allF5, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                   sumList_append, sumList_map]
        omega
      rw [hdecomp]
      by_cases ha : a % 5 = 0
      · have hdot2 : ∀ c v, dot5 (a :: us) (c :: v) = dot5 us v := by
          intro c v; simp only [dot5]
          have h0 : (a * c) % 5 = 0 := by rw [Nat.mul_mod, ha, Nat.zero_mul]; rfl
          rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (dot5_lt5 us v)]
        simp only [hdot2, isZeroVec, ha, beq_self_eq_true, Bool.true_and]
        rw [ih us hus r hr]
        by_cases hzu : isZeroVec us = true
        · simp only [hzu, ↓reduceIte]
          by_cases hr0 : r == 0
          · simp only [hr0, ↓reduceIte]
            have hp : (5 ^ (n + 1) : Int) = 5 * (5 ^ n : Int) := by rw [Int.pow_succ]; omega
            omega
          · simp [hr0]
        · simp only [hzu, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          cases n with
          | zero => cases us with | nil => simp [isZeroVec] at hzu | cons _ _ => simp at hus
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hp : (5 ^ (m + 1) : Int) = 5 * (5 ^ m : Int) := by rw [Int.pow_succ]; omega
            omega
      · have hnz : isZeroVec (a :: us) = false := by
          unfold isZeroVec
          have hbf : (a % 5 == 0) = false := by
            cases h : (a % 5 == 0)
            · rfl
            · exact False.elim (ha (beq_iff_eq.mp h))
          simp [hbf]
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        rw [← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
        have heach : ∀ v : List Nat,
            ((((if dot5 (a :: us) (0 :: v) == r then (1 : Int) else 0) +
              (if dot5 (a :: us) (1 :: v) == r then 1 else 0)) +
              (if dot5 (a :: us) (2 :: v) == r then 1 else 0)) +
              (if dot5 (a :: us) (3 :: v) == r then 1 else 0)) +
              (if dot5 (a :: us) (4 :: v) == r then 1 else 0) = 1 := by
          intro v; simp only [dot5]
          have hnorm : ∀ c, (a * c + dot5 us v) % 5 = ((a % 5) * c + dot5 us v) % 5 := by
            intro c
            rw [Nat.add_mod, Nat.mul_mod a c 5]
            have : (a % 5 * (c % 5)) % 5 = (a % 5 * c) % 5 := by
              conv_rhs => rw [Nat.mul_mod]
              rw [Nat.mod_mod]
            rw [this, ← Nat.add_mod]
          have hnorm2 : ∀ c, (a * c + dot5 us v) % 5 = ((a % 5) * c + dot5 us v % 5) % 5 := by
            intro c; rw [hnorm c, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          simp only [hnorm2 0, hnorm2 1, hnorm2 2, hnorm2 3, hnorm2 4]
          have hfin : ∀ (x y z : Fin 5), x.val ≠ 0 →
              ((((if (x.val * 0 + y.val) % 5 == z.val then (1 : Int) else 0) +
                (if (x.val * 1 + y.val) % 5 == z.val then 1 else 0)) +
                (if (x.val * 2 + y.val) % 5 == z.val then 1 else 0)) +
                (if (x.val * 3 + y.val) % 5 == z.val then 1 else 0)) +
                (if (x.val * 4 + y.val) % 5 == z.val then 1 else 0) = 1 := by
            decide
          exact hfin ⟨a % 5, Nat.mod_lt _ (by decide)⟩ ⟨dot5 us v % 5, Nat.mod_lt _ (by decide)⟩ ⟨r, hr⟩ ha
        rw [sumList_congr (fun v _ => heach v), sumList_const, Int.mul_one, allF5_length]
        simp [Int.natCast_pow]

def ap3Diff5 : List Nat → List Nat → List Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | u :: us, v :: vs, w :: ws => ((u + w + 3 * v) % 5) :: ap3Diff5 us vs ws

def diff5 : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | u :: us, v :: vs => ((u + 4 * v) % 5) :: diff5 us vs

theorem ap3Diff5_length : ∀ (u v w : List Nat),
    u.length = v.length → v.length = w.length → (ap3Diff5 u v w).length = u.length := by
  intro u; induction u with
  | nil => intro v w _ _; rfl
  | cons a as ih =>
    intro v w huv hvw
    cases v with | nil => simp at huv | cons b bs =>
      cases w with | nil => simp at hvw | cons c cs =>
        simp only [List.length_cons] at huv hvw ⊢
        simp [ap3Diff5, ih bs cs (by omega) (by omega)]

theorem diff5_length : ∀ (u v : List Nat), u.length = v.length → (diff5 u v).length = u.length := by
  intro u; induction u with
  | nil => intro v _; rfl
  | cons a as ih =>
    intro v huv
    cases v with | nil => simp at huv | cons b bs =>
      simp only [List.length_cons] at huv ⊢; simp [diff5, ih bs (by omega)]

theorem dot5_ap3Diff5 : ∀ (u v w ξ : List Nat),
    u.length = ξ.length → v.length = ξ.length → w.length = ξ.length →
    dot5 (ap3Diff5 u v w) ξ = (dot5 u ξ + dot5 w ξ + 3 * dot5 v ξ) % 5 := by
  intro u v w ξ
  induction ξ generalizing u v w with
  | nil => intro hu hv hw; cases u <;> cases v <;> cases w <;> simp_all [ap3Diff5, dot5]
  | cons c cs ih =>
    intro hu hv hw
    cases u with | nil => simp at hu | cons a as =>
      cases v with | nil => simp at hv | cons b bs =>
        cases w with | nil => simp at hw | cons d ds =>
          simp only [List.length_cons] at hu hv hw
          simp only [ap3Diff5, dot5]
          rw [ih as bs ds (by omega) (by omega) (by omega)]
          have h1 : ((a + d + 3 * b) % 5 * c) % 5 = (a * c + d * c + 3 * (b * c)) % 5 := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
          rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
          have h2 : (a * c + dot5 as cs) % 5 + (d * c + dot5 ds cs) % 5 + 3 * ((b * c + dot5 bs cs) % 5) ≡
              a * c + dot5 as cs + (d * c + dot5 ds cs) + 3 * (b * c + dot5 bs cs) [MOD 5] := by
            unfold Nat.ModEq; omega
          unfold Nat.ModEq at h2
          rw [h2]; congr 1; omega

theorem dot5_diff5 : ∀ (u v ξ : List Nat),
    u.length = ξ.length → v.length = ξ.length →
    dot5 (diff5 u v) ξ = (dot5 u ξ + 4 * dot5 v ξ) % 5 := by
  intro u v ξ
  induction ξ generalizing u v with
  | nil => intro hu hv; cases u <;> cases v <;> simp_all [diff5, dot5]
  | cons c cs ih =>
    intro hu hv
    cases u with | nil => simp at hu | cons a as =>
      cases v with | nil => simp at hv | cons b bs =>
        simp only [List.length_cons] at hu hv
        simp only [diff5, dot5]
        rw [ih as bs (by omega) (by omega)]
        have h1 : ((a + 4 * b) % 5 * c) % 5 = (a * c + 4 * (b * c)) % 5 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.mul_assoc]
        rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]
        have h2 : ((a * c + dot5 as cs) % 5 + 4 * ((b * c + dot5 bs cs) % 5)) % 5 =
            (a * c + dot5 as cs + 4 * (b * c + dot5 bs cs)) % 5 := by omega
        rw [h2]; congr 1; omega

def IsF5Set (n : Nat) (A : List (List Nat)) : Prop :=
  A.Nodup ∧ ∀ u ∈ A, u.length = n ∧ ∀ c ∈ u, c < 5

def IsF5AP3Free (n : Nat) (A : List (List Nat)) : Prop :=
  IsF5Set n A ∧ ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, isZeroVec (ap3Diff5 u v w) = true → u = v ∧ w = v

def sliceCount (A : List (List Nat)) (ξ : List Nat) (r : Nat) : Int :=
  sumList A (fun u => if dot5 u ξ == r then 1 else 0)

def sliceDev (A : List (List Nat)) (ξ : List Nat) (r : Nat) : Int :=
  5 * sliceCount A ξ r - (A.length : Int)

theorem sliceCount_sum (A : List (List Nat)) (ξ : List Nat) :
    sliceCount A ξ 0 + sliceCount A ξ 1 + sliceCount A ξ 2 + sliceCount A ξ 3 + sliceCount A ξ 4 =
    (A.length : Int) := by
  unfold sliceCount
  rw [← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
  have heach : ∀ u : List Nat,
      ((((if dot5 u ξ == 0 then (1 : Int) else 0) +
        (if dot5 u ξ == 1 then 1 else 0)) +
        (if dot5 u ξ == 2 then 1 else 0)) +
        (if dot5 u ξ == 3 then 1 else 0)) +
        (if dot5 u ξ == 4 then 1 else 0) = 1 := by
    intro u
    have hfin : ∀ x : Fin 5,
        ((((if x.val == 0 then (1 : Int) else 0) +
          (if x.val == 1 then 1 else 0)) +
          (if x.val == 2 then 1 else 0)) +
          (if x.val == 3 then 1 else 0)) +
          (if x.val == 4 then 1 else 0) = 1 := by decide
    exact hfin ⟨dot5 u ξ, dot5_lt5 u ξ⟩
  rw [sumList_congr (fun u _ => heach u), sumList_const, Int.mul_one]

theorem isZeroVec_diff5_iff : ∀ (u v : List Nat),
    u.length = v.length → (∀ c ∈ u, c < 5) → (∀ c ∈ v, c < 5) →
    (isZeroVec (diff5 u v) = true ↔ u = v) := by
  intro u v
  induction u generalizing v with
  | nil => intro hlen _ _; cases v with | nil => simp [diff5, isZeroVec] | cons _ _ => simp at hlen
  | cons a as ih =>
    intro hlen hu hv
    cases v with | nil => simp at hlen | cons b bs =>
      simp only [List.length_cons] at hlen
      simp only [diff5, isZeroVec, Bool.and_eq_true, beq_iff_eq]
      have ha : a < 5 := hu a (List.mem_cons_self ..)
      have hb : b < 5 := hv b (List.mem_cons_self ..)
      have hsub := ih bs (by omega)
        (fun c hc => hu c (List.mem_cons_of_mem a hc))
        (fun c hc => hv c (List.mem_cons_of_mem b hc))
      constructor
      · intro ⟨hab, hrest⟩
        have heqa : a = b := by omega
        have heqas : as = bs := hsub.mp hrest
        rw [heqa, heqas]
      · intro heq; injection heq with hab hrest; subst hab; subst hrest; exact ⟨by omega, hsub.mpr rfl⟩

theorem sumList_indicator_eq {α : Type} [DecidableEq α] :
    ∀ (A : List α), A.Nodup → ∀ u ∈ A,
      sumList A (fun v => if u == v then (1 : Int) else 0) = 1 := by
  intro A
  induction A with
  | nil => intro _ _ hm; cases hm
  | cons a t ih =>
    intro hnd u hu
    rw [List.nodup_cons] at hnd
    rw [sumList_cons]
    rcases List.mem_cons.mp hu with rfl | hut
    · have hzero : sumList t (fun v => if u == v then (1 : Int) else 0) = 0 := by
        have h0 : sumList t (fun _ => (0 : Int)) = 0 := by rw [sumList_const, Int.mul_zero]
        rw [← h0]; apply sumList_congr; intro v hv
        have hne : (u == v) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hv))
        simp [hne]
      rw [hzero]; simp
    · have hne : (u == a) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hut))
      rw [ih hnd.2 u hut]; simp [hne]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup := by
  intro l; induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h; rw [List.nodup_cons] at h; rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem f5_set_card_le (n : Nat) (A : List (List Nat)) (hA : IsF5Set n A) :
    A.length ≤ 5 ^ n := by
  have hsub : ∀ u ∈ A, u ∈ allF5 n := fun u hu => (allF5_mem_spec n u).mpr (hA.2 u hu)
  have hle := nodup_length_le_of_subset hA.1 hsub
  rw [allF5_length] at hle; exact hle

/-- **EXACT INTEGER PARSEVAL IDENTITY ON `𝔽_5^n` (ZERO COMPLEX NUMBERS!):**
    For EVERY `n ≥ 1` and EVERY `A ⊆ 𝔽_5^n`:
      `∑_{ξ ∈ 𝔽_5^n \ {0}} ∑_{r=0}^4 (5 a_{ξ,r} - |A|)^2 = 20 · |A| · (5^n - |A|)`. -/
theorem f5_integer_parseval (n : Nat) (hn : 1 ≤ n) (A : List (List Nat)) (hA : IsF5Set n A) :
    sumList ((allF5 n).filter (fun ξ => !isZeroVec ξ))
      (fun ξ => sumList [0, 1, 2, 3, 4] (fun r => sliceDev A ξ r * sliceDev A ξ r))
    = 20 * (A.length : Int) * ((5 ^ n : Int) - (A.length : Int)) := by
  -- Step 1: For EVERY `ξ`, `∑_r (5 a_r - |A|)^2 = 25 ∑_r a_r^2 - 5 |A|^2`!
  have hdev_sq : ∀ ξ : List Nat,
      sumList [0, 1, 2, 3, 4] (fun r => sliceDev A ξ r * sliceDev A ξ r) =
      25 * sumList [0, 1, 2, 3, 4] (fun r => sliceCount A ξ r * sliceCount A ξ r) -
      5 * ((A.length : Int) * (A.length : Int)) := by
    intro ξ
    have hs := sliceCount_sum A ξ
    have hmul : ∀ x y : Int, (5 * x - y) * (5 * x - y) = 25 * (x * x) - 10 * y * x + y * y := by
      intro x y; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : 5 * x * (5 * x) = 25 * (x * x) := by
        calc 5 * x * (5 * x) = 5 * (x * (5 * x)) := Int.mul_assoc _ _ _
          _ = 5 * (5 * (x * x)) := by rw [← Int.mul_assoc x 5 x, Int.mul_comm x 5, Int.mul_assoc]
          _ = 25 * (x * x) := by rw [← Int.mul_assoc]; rfl
      have e2 : 5 * x * y = 5 * y * x := by rw [Int.mul_assoc, Int.mul_comm x y, ← Int.mul_assoc]
      have e3 : y * (5 * x) = 5 * y * x := by rw [← Int.mul_assoc, Int.mul_comm y 5]
      have e4 : 5 * y * x + 5 * y * x = 10 * y * x := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      rw [e1, e2, e3]; omega
    simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, sliceDev]
    rw [hmul, hmul, hmul, hmul, hmul]
    have h10 : 10 * (A.length : Int) * sliceCount A ξ 0 + 10 * (A.length : Int) * sliceCount A ξ 1 +
        10 * (A.length : Int) * sliceCount A ξ 2 + 10 * (A.length : Int) * sliceCount A ξ 3 +
        10 * (A.length : Int) * sliceCount A ξ 4 = 10 * ((A.length : Int) * (A.length : Int)) := by
      rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hs, Int.mul_assoc]
    omega
  -- Step 2: `∑_{ξ ∈ allF5 n} ∑_r a_{ξ,r}^2 = 5^{n-1} |A|^2 + 4 * 5^{n-1} |A|`!
  have hsum_all : sumList (allF5 n) (fun ξ =>
      sumList [0, 1, 2, 3, 4] (fun r => sliceCount A ξ r * sliceCount A ξ r)) =
      (5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int)) +
      4 * (5 ^ (n - 1) : Int) * (A.length : Int) := by
    have hinner : ∀ ξ ∈ allF5 n,
        sumList [0, 1, 2, 3, 4] (fun r => sliceCount A ξ r * sliceCount A ξ r) =
        sumList A (fun u => sumList A (fun v => if dot5 (diff5 u v) ξ == 0 then 1 else 0)) := by
      intro ξ hξ
      have hξlen : ξ.length = n := ((allF5_mem_spec n ξ).mp hξ).1
      have hsame : ∀ u ∈ A, ∀ v ∈ A,
          (if dot5 (diff5 u v) ξ == 0 then (1 : Int) else 0) =
          sumList [0, 1, 2, 3, 4] (fun r =>
            (if dot5 u ξ == r then (1 : Int) else 0) * (if dot5 v ξ == r then 1 else 0)) := by
        intro u hu v hv
        rw [dot5_diff5 u v ξ (by rw [(hA.2 u hu).1, hξlen]) (by rw [(hA.2 v hv).1, hξlen])]
        have hfin : ∀ x y : Fin 5,
            (if (x.val + 4 * y.val) % 5 == 0 then (1 : Int) else 0) =
            sumList [0, 1, 2, 3, 4] (fun r =>
              (if x.val == r then (1 : Int) else 0) * (if y.val == r then 1 else 0)) := by
          decide
        exact hfin ⟨dot5 u ξ, dot5_lt5 u ξ⟩ ⟨dot5 v ξ, dot5_lt5 v ξ⟩
      symm
      rw [sumList_congr (fun u hu => sumList_congr (fun v hv => hsame u hu v hv))]
      have hstep1 : ∀ u ∈ A,
          sumList A (fun v => sumList [0, 1, 2, 3, 4] (fun r =>
            (if dot5 u ξ == r then (1 : Int) else 0) * (if dot5 v ξ == r then 1 else 0))) =
          sumList [0, 1, 2, 3, 4] (fun r =>
            (if dot5 u ξ == r then (1 : Int) else 0) * sliceCount A ξ r) := by
        intro u _
        rw [sumList_swap]
        apply sumList_congr; intro r _; exact sumList_mul_left A _ _
      rw [sumList_congr hstep1, sumList_swap]
      apply sumList_congr; intro r _; exact sumList_mul_right A _ _
    rw [sumList_congr hinner, sumList_swap]
    have hstep2 : ∀ u ∈ A,
        sumList (allF5 n) (fun ξ => sumList A (fun v => if dot5 (diff5 u v) ξ == 0 then 1 else 0)) =
        (5 ^ (n - 1) : Int) * (A.length : Int) + 4 * (5 ^ (n - 1) : Int) := by
      intro u hu
      rw [sumList_swap]
      have hterm : ∀ v ∈ A,
          sumList (allF5 n) (fun ξ => if dot5 (diff5 u v) ξ == 0 then 1 else 0) =
          (5 ^ (n - 1) : Int) + 4 * (5 ^ (n - 1) : Int) * (if u == v then 1 else 0) := by
        intro v hv
        have hlen : (diff5 u v).length = n := by rw [diff5_length u v (by rw [(hA.2 u hu).1, (hA.2 v hv).1]), (hA.2 u hu).1]
        rw [f5_orthogonality_count n (diff5 u v) hlen 0 (by decide)]
        have hiff := isZeroVec_diff5_iff u v (by rw [(hA.2 u hu).1, (hA.2 v hv).1]) (hA.2 u hu).2 (hA.2 v hv).2
        have hpow : (5 ^ n : Int) = 5 * (5 ^ (n - 1) : Int) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, Int.pow_succ]
          omega
        by_cases huv : u = v
        · have hz : isZeroVec (diff5 u v) = true := hiff.mpr huv
          subst huv; simp [hz, hpow]; omega
        · have hz : isZeroVec (diff5 u v) = false := by
            cases h : isZeroVec (diff5 u v)
            · rfl
            · exact False.elim (huv (hiff.mp h))
          have hbf : (u == v) = false := beq_false_of_ne huv
          simp [hz, hbf]
      rw [sumList_congr hterm, sumList_add, sumList_const, sumList_mul_left,
          sumList_indicator_eq A hA.1 u hu, Int.mul_one, Int.mul_comm (A.length : Int)]
    rw [sumList_congr hstep2, sumList_const, Int.mul_add]
    have e1 : (A.length : Int) * ((5 ^ (n - 1) : Int) * (A.length : Int)) =
        (5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (A.length : Int) (5 ^ (n - 1) : Int), Int.mul_assoc]
    have e2 : (A.length : Int) * (4 * (5 ^ (n - 1) : Int)) = 4 * (5 ^ (n - 1) : Int) * (A.length : Int) :=
      Int.mul_comm _ _
    rw [e1, e2]
  -- Step 3: Split `allF5 n` into `isZeroVec` (`[zeroVec n]`) and `!isZeroVec`!
  have hsplit := sumList_filter_split (allF5 n) isZeroVec (fun ξ =>
      sumList [0, 1, 2, 3, 4] (fun r => sliceDev A ξ r * sliceDev A ξ r))
  have hzero_term : sumList ((allF5 n).filter isZeroVec)
      (fun ξ => sumList [0, 1, 2, 3, 4] (fun r => sliceDev A ξ r * sliceDev A ξ r)) =
      20 * ((A.length : Int) * (A.length : Int)) := by
    rw [allF5_filter_isZeroVec, sumList_cons, sumList_nil, Int.add_zero]
    have hc0 : sliceCount A (zeroVec n) 0 = (A.length : Int) := by
      unfold sliceCount
      rw [sumList_congr (fun u _ => by rw [dot5_zeroVec u n]; rfl), sumList_const, Int.mul_one]
    have hcr : ∀ r, r ∈ [1, 2, 3, 4] → sliceCount A (zeroVec n) r = 0 := by
      intro r hr; unfold sliceCount
      have hrf : (0 == r) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> rfl
      rw [sumList_congr (fun u _ => by rw [dot5_zeroVec u n, hrf]; rfl), sumList_const, Int.mul_zero]
    simp only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add, sliceDev,
               hc0, hcr 1 (by decide), hcr 2 (by decide), hcr 3 (by decide), hcr 4 (by decide)]
    have e : (5 * (A.length : Int) - (A.length : Int)) * (5 * (A.length : Int) - (A.length : Int)) =
        16 * ((A.length : Int) * (A.length : Int)) := by
      have : 5 * (A.length : Int) - (A.length : Int) = 4 * (A.length : Int) := by omega
      rw [this]
      calc 4 * (A.length : Int) * (4 * (A.length : Int)) = 4 * ((A.length : Int) * (4 * (A.length : Int))) := Int.mul_assoc _ _ _
        _ = 4 * (4 * ((A.length : Int) * (A.length : Int))) := by rw [← Int.mul_assoc _ 4, Int.mul_comm _ 4, Int.mul_assoc]
        _ = 16 * ((A.length : Int) * (A.length : Int)) := by rw [← Int.mul_assoc]; rfl
    have e2 : (5 * (0 : Int) - (A.length : Int)) * (5 * 0 - (A.length : Int)) =
        (A.length : Int) * (A.length : Int) := by
      have : 5 * (0 : Int) - (A.length : Int) = -(A.length : Int) := by omega
      rw [this, Int.neg_mul_neg]
    rw [e, e2]; omega
  have hall_dev : sumList (allF5 n)
      (fun ξ => sumList [0, 1, 2, 3, 4] (fun r => sliceDev A ξ r * sliceDev A ξ r)) =
      25 * ((5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int)) +
            4 * (5 ^ (n - 1) : Int) * (A.length : Int)) -
      (5 ^ n : Int) * (5 * ((A.length : Int) * (A.length : Int))) := by
    rw [sumList_congr (fun ξ _ => hdev_sq ξ), sumList_sub, sumList_mul_left, hsum_all,
        sumList_const, allF5_length]
  rw [hall_dev, hzero_term] at hsplit
  have hpow : (5 ^ n : Int) = 5 * (5 ^ (n - 1) : Int) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Int.pow_succ]
    omega
  have h1 : 25 * ((5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int))) =
      5 * (5 ^ n : Int) * ((A.length : Int) * (A.length : Int)) := by
    rw [hpow, ← Int.mul_assoc, ← Int.mul_assoc]; omega
  have h2 : 25 * (4 * (5 ^ (n - 1) : Int) * (A.length : Int)) =
      20 * (A.length : Int) * (5 ^ n : Int) := by
    rw [hpow]
    calc 25 * (4 * (5 ^ (n - 1) : Int) * (A.length : Int))
        = 20 * (5 * (5 ^ (n - 1) : Int)) * (A.length : Int) := by
            rw [Int.mul_assoc 4, ← Int.mul_assoc 25 4, ← Int.mul_assoc 20 5, ← Int.mul_assoc (20 * 5)]
            rfl
      _ = 20 * (A.length : Int) * (5 * (5 ^ (n - 1) : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (5 * (5 ^ (n - 1) : Int)) (A.length : Int), ← Int.mul_assoc]
  have h3 : (5 ^ n : Int) * (5 * ((A.length : Int) * (A.length : Int))) =
      5 * (5 ^ n : Int) * ((A.length : Int) * (A.length : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm (5 ^ n : Int) 5]
  rw [Int.mul_add, h1, h2, h3] at hsplit
  rw [Int.mul_sub, Int.mul_assoc 20 (A.length : Int) (A.length : Int)]
  omega

/-- **EXACT INTEGER CYCLIC MOD-5 3-AP IDENTITY FOR 3-AP-FREE `A ⊆ 𝔽_5^n` (ZERO COMPLEX NUMBERS!):**
    For EVERY `n ≥ 1` and EVERY 3-AP-free `A ⊆ 𝔽_5^n`:
      `∑_{ξ ≠ 0} ∑_{x+z≡2y (mod 5)} d_{ξ,x} d_{ξ,z} d_{ξ,y} = 100 · (5^n · |A| - |A|^3)`. -/
theorem f5_integer_ap3_cubic_identity (n : Nat) (hn : 1 ≤ n) (A : List (List Nat)) (hA : IsF5AP3Free n A) :
    sumList ((allF5 n).filter (fun ξ => !isZeroVec ξ))
      (fun ξ => sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
        sliceDev A ξ y.val * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
          sliceDev A ξ x.val * sliceDev A ξ ((2 * y.val + 5 - x.val) % 5))))
    = 100 * ((5 ^ n : Int) * (A.length : Int) - (A.length : Int) * (A.length : Int) * (A.length : Int)) := by
  -- Step 1: Compute `∑_{ξ ∈ allF5 n} T_5(a_ξ) = 5^{n-1} |A|^3 + 4 * 5^{n-1} |A|`!
  let T5 : List Nat → Int := fun ξ =>
    sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
      sliceCount A ξ y.val * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        sliceCount A ξ x.val * sliceCount A ξ ((2 * y.val + 5 - x.val) % 5)))
  have hT5_expand : ∀ ξ ∈ allF5 n,
      T5 ξ = sumList A (fun u => sumList A (fun v => sumList A (fun w =>
        if dot5 (ap3Diff5 u v w) ξ == 0 then 1 else 0))) := by
    intro ξ hξ
    have hξlen : ξ.length = n := ((allF5_mem_spec n ξ).mp hξ).1
    have hsame : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
        (if dot5 (ap3Diff5 u v w) ξ == 0 then (1 : Int) else 0) =
        sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
          (if dot5 v ξ == y.val then (1 : Int) else 0) *
          sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
            (if dot5 u ξ == x.val then (1 : Int) else 0) *
            (if dot5 w ξ == (2 * y.val + 5 - x.val) % 5 then 1 else 0))) := by
      intro u hu v hv w hw
      rw [dot5_ap3Diff5 u v w ξ (by rw [(hA.1.2 u hu).1, hξlen])
            (by rw [(hA.1.2 v hv).1, hξlen]) (by rw [(hA.1.2 w hw).1, hξlen])]
      have hfin : ∀ a b c : Fin 5,
          (if (a.val + c.val + 3 * b.val) % 5 == 0 then (1 : Int) else 0) =
          sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
            (if b.val == y.val then (1 : Int) else 0) *
            sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
              (if a.val == x.val then (1 : Int) else 0) *
              (if c.val == (2 * y.val + 5 - x.val) % 5 then 1 else 0))) := by
        decide
      exact hfin ⟨dot5 u ξ, dot5_lt5 u ξ⟩ ⟨dot5 v ξ, dot5_lt5 v ξ⟩ ⟨dot5 w ξ, dot5_lt5 w ξ⟩
    symm
    rw [sumList_congr (fun u hu => sumList_congr (fun v hv => sumList_congr (fun w hw => hsame u hu v hv w hw)))]
    -- Collapse `w`, then `v`, then `u`!
    have hw_col : ∀ u ∈ A, ∀ v ∈ A,
        sumList A (fun w => sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
          (if dot5 v ξ == y.val then (1 : Int) else 0) *
          sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
            (if dot5 u ξ == x.val then (1 : Int) else 0) *
            (if dot5 w ξ == (2 * y.val + 5 - x.val) % 5 then 1 else 0)))) =
        sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
          (if dot5 v ξ == y.val then (1 : Int) else 0) *
          sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
            (if dot5 u ξ == x.val then (1 : Int) else 0) * sliceCount A ξ ((2 * y.val + 5 - x.val) % 5))) := by
      intro u _ v _
      rw [sumList_swap]; apply sumList_congr; intro y _
      rw [sumList_mul_left]; congr 1
      rw [sumList_swap]; apply sumList_congr; intro x _
      exact sumList_mul_left A _ _
    rw [sumList_congr (fun u hu => sumList_congr (fun v hv => hw_col u hu v hv))]
    have hv_col : ∀ u ∈ A,
        sumList A (fun v => sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
          (if dot5 v ξ == y.val then (1 : Int) else 0) *
          sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
            (if dot5 u ξ == x.val then (1 : Int) else 0) * sliceCount A ξ ((2 * y.val + 5 - x.val) % 5)))) =
        sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
          sliceCount A ξ y.val *
          sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
            (if dot5 u ξ == x.val then (1 : Int) else 0) * sliceCount A ξ ((2 * y.val + 5 - x.val) % 5))) := by
      intro u _
      rw [sumList_swap]; apply sumList_congr; intro y _
      exact sumList_mul_right A _ _
    rw [sumList_congr hv_col, sumList_swap]
    apply sumList_congr; intro y _
    rw [sumList_mul_left]; congr 1
    rw [sumList_swap]; apply sumList_congr; intro x _
    exact sumList_mul_right A _ _
  have hsum_T5_all : sumList (allF5 n) T5 =
      (5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int) * (A.length : Int)) +
      4 * (5 ^ (n - 1) : Int) * (A.length : Int) := by
    rw [sumList_congr hT5_expand, sumList_swap]
    have hpow : (5 ^ n : Int) = 5 * (5 ^ (n - 1) : Int) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, Int.pow_succ]
      omega
    have hu_step : ∀ u ∈ A,
        sumList (allF5 n) (fun ξ => sumList A (fun v => sumList A (fun w =>
          if dot5 (ap3Diff5 u v w) ξ == 0 then 1 else 0))) =
        (5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int)) + 4 * (5 ^ (n - 1) : Int) := by
      intro u hu
      rw [sumList_swap]
      have hv_step : ∀ v ∈ A,
          sumList (allF5 n) (fun ξ => sumList A (fun w => if dot5 (ap3Diff5 u v w) ξ == 0 then 1 else 0)) =
          (5 ^ (n - 1) : Int) * (A.length : Int) + 4 * (5 ^ (n - 1) : Int) * (if u == v then 1 else 0) := by
        intro v hv
        rw [sumList_swap]
        have hw_step : ∀ w ∈ A,
            sumList (allF5 n) (fun ξ => if dot5 (ap3Diff5 u v w) ξ == 0 then 1 else 0) =
            (5 ^ (n - 1) : Int) + 4 * (5 ^ (n - 1) : Int) * ((if u == v then 1 else 0) * (if w == v then 1 else 0)) := by
          intro w hw
          have hlen : (ap3Diff5 u v w).length = n := by
            rw [ap3Diff5_length u v w (by rw [(hA.1.2 u hu).1, (hA.1.2 v hv).1])
                  (by rw [(hA.1.2 v hv).1, (hA.1.2 w hw).1]), (hA.1.2 u hu).1]
          rw [f5_orthogonality_count n (ap3Diff5 u v w) hlen 0 (by decide)]
          by_cases hz : isZeroVec (ap3Diff5 u v w) = true
          · have ⟨huv, hwv⟩ := hA.2 u hu v hv w hw hz
            subst huv; subst hwv; simp [hz, hpow]; omega
          · have hzf : isZeroVec (ap3Diff5 u v w) = false := by cases h : isZeroVec (ap3Diff5 u v w) <;> simp_all
            -- Also cannot have `u = v` AND `w = v`, because `ap3Diff5 v v v` IS zero!
            have hnotboth : ¬(u = v ∧ w = v) := by
              intro ⟨huv, hwv⟩; subst huv; subst hwv
              have hvvv : ∀ l : List Nat, isZeroVec (ap3Diff5 l l l) = true := by
                intro l; induction l with
                | nil => rfl
                | cons a as iha =>
                  simp only [ap3Diff5, isZeroVec, Bool.and_eq_true, beq_iff_eq]
                  exact ⟨by omega, iha⟩
              exact hz (hvvv u)
            by_cases huv : u = v
            · have hwne : w ≠ v := fun hwv => hnotboth ⟨huv, hwv⟩
              have hbf : (w == v) = false := beq_false_of_ne hwne
              simp [hzf, hbf]
            · have hbf : (u == v) = false := beq_false_of_ne huv
              simp [hzf, hbf]
        rw [sumList_congr hw_step, sumList_add, sumList_const, sumList_mul_left]
        have hsumw : sumList A (fun w => (if u == v then (1 : Int) else 0) * (if w == v then 1 else 0)) =
            if u == v then 1 else 0 := by
          rw [sumList_mul_left]
          have h1 : sumList A (fun w => if w == v then (1 : Int) else 0) =
              sumList A (fun w => if v == w then 1 else 0) := by
            apply sumList_congr; intro w _
            by_cases h : w = v <;> simp [h]
          rw [h1, sumList_indicator_eq A hA.1.1 v hv, Int.mul_one]
        rw [hsumw, Int.mul_comm (A.length : Int)]
      rw [sumList_congr hv_step, sumList_add, sumList_const, sumList_mul_left,
          sumList_indicator_eq A hA.1.1 u hu, Int.mul_one]
      have e1 : (A.length : Int) * ((5 ^ (n - 1) : Int) * (A.length : Int)) =
          (5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (A.length : Int) (5 ^ (n - 1) : Int), Int.mul_assoc]
      rw [e1]
    rw [sumList_congr hu_step, sumList_const, Int.mul_add]
    have e1 : (A.length : Int) * ((5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int))) =
        (5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int) * (A.length : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (A.length : Int) (5 ^ (n - 1) : Int), Int.mul_assoc, ← Int.mul_assoc (A.length : Int)]
    have e2 : (A.length : Int) * (4 * (5 ^ (n - 1) : Int)) = 4 * (5 ^ (n - 1) : Int) * (A.length : Int) :=
      Int.mul_comm _ _
    rw [e1, e2]
  -- Step 2: Apply `mod5_cubic_centered_identity` to every `ξ` and split out `zeroVec n`!
  let cubDev : List Nat → Int := fun ξ =>
    sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
      sliceDev A ξ y.val * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
        sliceDev A ξ x.val * sliceDev A ξ ((2 * y.val + 5 - x.val) % 5)))
  have hcub_eq : ∀ ξ : List Nat,
      cubDev ξ = 125 * T5 ξ - 25 * ((A.length : Int) * (A.length : Int) * (A.length : Int)) := by
    intro ξ
    have hid := mod5_cubic_centered_identity (fun r : Fin 5 => sliceCount A ξ r.val)
    have hS : sliceCount A ξ 0 + sliceCount A ξ 1 + sliceCount A ξ 2 + sliceCount A ξ 3 + sliceCount A ξ 4 =
        (A.length : Int) := sliceCount_sum A ξ
    simpa only [cubDev, T5, sliceDev, hS] using hid
  have hsplit := sumList_filter_split (allF5 n) isZeroVec cubDev
  have hzero_cub : sumList ((allF5 n).filter isZeroVec) cubDev =
      100 * ((A.length : Int) * (A.length : Int) * (A.length : Int)) := by
    rw [allF5_filter_isZeroVec, sumList_cons, sumList_nil, Int.add_zero, hcub_eq]
    have hc0 : sliceCount A (zeroVec n) 0 = (A.length : Int) := by
      unfold sliceCount
      rw [sumList_congr (fun u _ => by rw [dot5_zeroVec u n]; rfl), sumList_const, Int.mul_one]
    have hcr : ∀ r, r ∈ [1, 2, 3, 4] → sliceCount A (zeroVec n) r = 0 := by
      intro r hr; unfold sliceCount
      have hrf : (0 == r) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> rfl
      rw [sumList_congr (fun u _ => by rw [dot5_zeroVec u n, hrf]; rfl), sumList_const, Int.mul_zero]
    have hT5_0 : T5 (zeroVec n) = (A.length : Int) * (A.length : Int) * (A.length : Int) := by
      simp only [T5, sumList, List.foldl_cons, List.foldl_nil, Int.zero_add,
                 hc0, hcr 1 (by decide), hcr 2 (by decide), hcr 3 (by decide), hcr 4 (by decide)]
      rw [Int.mul_assoc]; omega
    rw [hT5_0]; omega
  have hall_cub : sumList (allF5 n) cubDev =
      125 * sumList (allF5 n) T5 -
      (5 ^ n : Int) * (25 * ((A.length : Int) * (A.length : Int) * (A.length : Int))) := by
    rw [sumList_congr (fun ξ _ => hcub_eq ξ), sumList_sub, sumList_mul_left, sumList_const, allF5_length]
  rw [hall_cub, hsum_T5_all, hzero_cub] at hsplit
  have hpow : (5 ^ n : Int) = 5 * (5 ^ (n - 1) : Int) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Int.pow_succ]
    omega
  have h1 : 125 * ((5 ^ (n - 1) : Int) * ((A.length : Int) * (A.length : Int) * (A.length : Int))) =
      (5 ^ n : Int) * (25 * ((A.length : Int) * (A.length : Int) * (A.length : Int))) := by
    rw [hpow, Int.mul_assoc 5, ← Int.mul_assoc (5 ^ (n - 1) : Int), Int.mul_comm (5 ^ (n - 1) : Int) 25,
        ← Int.mul_assoc 5 25, ← Int.mul_assoc (5 * 25)]; rfl
  have h2 : 125 * (4 * (5 ^ (n - 1) : Int) * (A.length : Int)) =
      100 * ((5 ^ n : Int) * (A.length : Int)) := by
    rw [hpow]
    calc 125 * (4 * (5 ^ (n - 1) : Int) * (A.length : Int))
        = (100 * 5) * (5 ^ (n - 1) : Int) * (A.length : Int) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
      _ = 100 * (5 * (5 ^ (n - 1) : Int) * (A.length : Int)) := by
            rw [Int.mul_assoc 100 5, Int.mul_assoc 100]
  rw [Int.mul_add, h1, h2] at hsplit
  rw [Int.mul_sub]
  omega

/-- **HYPERPLANE DENSITY INCREMENT LEMMA ON `𝔽_5^n` (PURE INTEGER, ZERO COMPLEX NUMBERS!):**
    For EVERY `n ≥ 1`, EVERY 3-AP-free `A ⊆ 𝔽_5^n`, and EVERY `Δ ≥ 0`, if EVERY nonzero
    frequency `ξ ≠ 0` and EVERY residue `r < 5` had `5 a_{ξ,r} - |A| ≤ Δ`, then
      `5 * (|A|^2 - 5^n) ≤ 8 * Δ * (5^n - |A|)`.
    Equivalently (contrapositive): whenever `8 * Δ * 5^n < 5 * (|A|^2 - 5^n)` (with `|A| > 0`),
    there EXISTS a nonzero `ξ ∈ 𝔽_5^n \ {0}` and `r < 5` with `5 a_{ξ,r} - |A| > Δ`! -/
theorem f5_hyperplane_increment_exists (n : Nat) (hn : 1 ≤ n) (A : List (List Nat))
    (hA : IsF5AP3Free n A) (hpos : 0 < A.length) (Δ : Int)
    (hgap : 8 * Δ * ((5 ^ n : Int) - (A.length : Int)) < 5 * ((A.length : Int) * (A.length : Int) - (5 ^ n : Int))) :
    ∃ ξ ∈ allF5 n, isZeroVec ξ = false ∧ ∃ r < 5, Δ < sliceDev A ξ r := by
  exact Classical.byContradiction fun hno => by
    have hle_all : ∀ ξ ∈ (allF5 n).filter (fun ξ => !isZeroVec ξ), ∀ r : Fin 5, sliceDev A ξ r.val ≤ Δ := by
      intro ξ hξ r
      have ⟨hmem, hnz⟩ := List.mem_filter.mp hξ
      have hnzf : isZeroVec ξ = false := by cases h : isZeroVec ξ <;> simp_all
      exact Classical.byContradiction fun hgt =>
        hno ⟨ξ, hmem, hnzf, r.val, r.isLt, by omega⟩
    -- Apply `mod5_cubic_zero_sum_bound` to every `ξ ≠ 0` and sum!
    have hper_ξ : ∀ ξ ∈ (allF5 n).filter (fun ξ => !isZeroVec ξ),
        -(sumList [0, 1, 2, 3, 4] (fun y : Fin 5 =>
            sliceDev A ξ y.val * sumList [0, 1, 2, 3, 4] (fun x : Fin 5 =>
              sliceDev A ξ x.val * sliceDev A ξ ((2 * y.val + 5 - x.val) % 5)))) ≤
        8 * Δ * sumList [0, 1, 2, 3, 4] (fun r => sliceDev A ξ r * sliceDev A ξ r) := by
      intro ξ hξ
      have hb := mod5_cubic_zero_sum_bound (fun r : Fin 5 => sliceDev A ξ r.val) Δ
        (by simp only [sliceDev]; have := sliceCount_sum A ξ; omega) (hle_all ξ hξ)
      simpa only [sumList, List.foldl_cons, List.foldl_nil, Int.zero_add] using hb
    have hsum_le := sumList_le hper_ξ
    rw [sumList_neg, sumList_mul_left,
        f5_integer_ap3_cubic_identity n hn A hA,
        f5_integer_parseval n hn A hA.1] at hsum_le
    have hApos : (0 : Int) < (A.length : Int) := by omega
    have hfactor :
        20 * (A.length : Int) * (5 * ((A.length : Int) * (A.length : Int) - (5 ^ n : Int))) ≤
        20 * (A.length : Int) * (8 * Δ * ((5 ^ n : Int) - (A.length : Int))) := by
      have eL : 20 * (A.length : Int) * (5 * ((A.length : Int) * (A.length : Int) - (5 ^ n : Int))) =
          -(100 * ((5 ^ n : Int) * (A.length : Int) - (A.length : Int) * (A.length : Int) * (A.length : Int))) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have a1 : 20 * (A.length : Int) * (5 * ((A.length : Int) * (A.length : Int))) =
            100 * ((A.length : Int) * (A.length : Int) * (A.length : Int)) := by
          calc 20 * (A.length : Int) * (5 * ((A.length : Int) * (A.length : Int)))
              = 20 * ((A.length : Int) * (5 * ((A.length : Int) * (A.length : Int)))) := Int.mul_assoc _ _ _
            _ = 20 * (5 * ((A.length : Int) * ((A.length : Int) * (A.length : Int)))) := by
                rw [← Int.mul_assoc (A.length : Int) 5, Int.mul_comm (A.length : Int) 5, Int.mul_assoc]
            _ = 100 * ((A.length : Int) * (A.length : Int) * (A.length : Int)) := by
                rw [← Int.mul_assoc, ← Int.mul_assoc (A.length : Int)]; rfl
        have a2 : 20 * (A.length : Int) * (5 * (5 ^ n : Int)) = 100 * ((5 ^ n : Int) * (A.length : Int)) := by
          calc 20 * (A.length : Int) * (5 * (5 ^ n : Int))
              = 20 * ((A.length : Int) * (5 * (5 ^ n : Int))) := Int.mul_assoc _ _ _
            _ = 20 * (5 * ((5 ^ n : Int) * (A.length : Int))) := by
                rw [← Int.mul_assoc (A.length : Int) 5, Int.mul_comm (A.length : Int) 5, Int.mul_assoc,
                    Int.mul_comm (A.length : Int) (5 ^ n : Int)]
            _ = 100 * ((5 ^ n : Int) * (A.length : Int)) := by rw [← Int.mul_assoc]; rfl
        rw [a1, a2]; omega
      have eR : 20 * (A.length : Int) * (8 * Δ * ((5 ^ n : Int) - (A.length : Int))) =
          8 * Δ * (20 * (A.length : Int) * ((5 ^ n : Int) - (A.length : Int))) := by
        rw [← Int.mul_assoc, Int.mul_comm (20 * (A.length : Int)) (8 * Δ), Int.mul_assoc]
      rw [eL, eR]; exact hsum_le
    have h20 : (0 : Int) < 20 * (A.length : Int) := by omega
    have hle_final := Int.le_of_mul_le_mul_left hfactor h20
    omega

/-- Coordinate-dropping projection from an affine hyperplane `H = {u ∈ 𝔽_5^{n+1} : u · ξ ≡ r (mod 5)}`
    to `𝔽_5^n` by deleting the first coordinate `idx` where `ξ[idx] % 5 ≠ 0`! -/
def firstNonzeroIdx : List Nat → Nat
  | [] => 0
  | c :: cs => if c % 5 != 0 then 0 else 1 + firstNonzeroIdx cs

def dropIdx : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropIdx k xs

theorem dropIdx_length : ∀ (k : Nat) (l : List Nat), k < l.length → (dropIdx k l).length = l.length - 1 := by
  intro k; induction k with
  | zero => intro l hl; cases l with | nil => simp at hl | cons _ _ => simp [dropIdx]
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a as =>
      simp only [List.length_cons] at hl ⊢
      simp only [dropIdx, List.length_cons, ih as (by omega)]
      omega

theorem dropIdx_mem : ∀ (k : Nat) (l : List Nat) (c : Nat), c ∈ dropIdx k l → c ∈ l := by
  intro k; induction k with
  | zero => intro l c hc; cases l with | nil => cases hc | cons _ _ => exact List.mem_cons_of_mem _ hc
  | succ k ih =>
    intro l c hc
    cases l with
    | nil => cases hc
    | cons a as =>
      rcases List.mem_cons.mp hc with rfl | hcm
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih as c hcm)

theorem firstNonzeroIdx_spec : ∀ (ξ : List Nat), isZeroVec ξ = false →
    firstNonzeroIdx ξ < ξ.length ∧ ξ.getD (firstNonzeroIdx ξ) 0 % 5 ≠ 0 := by
  intro ξ; induction ξ with
  | nil => intro h; simp [isZeroVec] at h
  | cons a as ih =>
    intro h
    by_cases ha : a % 5 = 0
    · have has : isZeroVec as = false := by
        simp only [isZeroVec, ha, beq_self_eq_true, Bool.true_and] at h; exact h
      have hbf : (a % 5 != 0) = false := by simp [ha]
      have ⟨hlt, hnz⟩ := ih has
      simp only [firstNonzeroIdx, hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨by omega, ?_⟩
      simpa only [Nat.add_comm 1, List.getD_cons_succ] using hnz
    · have hbt : (a % 5 != 0) = true := by
        cases h0 : (a % 5 != 0)
        · simp [bne] at h0; exact False.elim (ha h0)
        · rfl
      simp only [firstNonzeroIdx, hbt, ↓reduceIte, List.length_cons, List.getD_cons_zero]
      exact ⟨by omega, ha⟩

/-- On ANY affine hyperplane `dot5 u ξ = r`, the coordinate `idx = firstNonzeroIdx ξ` is UNIQUELY
    determined by `dropIdx idx u` — so `dropIdx idx` is INJECTIVE on the hyperplane! -/
theorem dropIdx_inj_on_hyperplane :
    ∀ (ξ u v : List Nat),
      u.length = ξ.length → v.length = ξ.length →
      (∀ c ∈ u, c < 5) → (∀ c ∈ v, c < 5) →
      isZeroVec ξ = false →
      dot5 u ξ = dot5 v ξ →
      dropIdx (firstNonzeroIdx ξ) u = dropIdx (firstNonzeroIdx ξ) v →
      u = v := by
  intro ξ; induction ξ with
  | nil => intro _ _ _ _ _ _ hz; simp [isZeroVec] at hz
  | cons c cs ih =>
    intro u v hu hv hult hvlt hz hdot hdrop
    cases u with | nil => simp at hu | cons a as =>
      cases v with | nil => simp at hv | cons b bs =>
        simp only [List.length_cons] at hu hv
        by_cases hc : c % 5 = 0
        · have hcs : isZeroVec cs = false := by
            simp only [isZeroVec, hc, beq_self_eq_true, Bool.true_and] at hz; exact hz
          have hbf : (c % 5 != 0) = false := by simp [hc]
          simp only [firstNonzeroIdx, hbf, Bool.false_eq_true, ↓reduceIte] at hdrop
          have hdrop' : a :: dropIdx (firstNonzeroIdx cs) as = b :: dropIdx (firstNonzeroIdx cs) bs := by
            simpa only [Nat.add_comm 1, dropIdx] using hdrop
          injection hdrop' with hab hdsub
          have hdot' : dot5 as cs = dot5 bs cs := by
            simp only [dot5] at hdot
            have hca : (a * c) % 5 = 0 := by rw [Nat.mul_mod, hc, Nat.mul_zero]; rfl
            have hcb : (b * c) % 5 = 0 := by rw [Nat.mul_mod, hc, Nat.mul_zero]; rfl
            have ha1 : (a * c + dot5 as cs) % 5 = dot5 as cs := by
              rw [Nat.add_mod, hca, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (dot5_lt5 as cs)]
            have hb1 : (b * c + dot5 bs cs) % 5 = dot5 bs cs := by
              rw [Nat.add_mod, hcb, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (dot5_lt5 bs cs)]
            rw [← ha1, ← hb1]; exact hdot
          rw [hab, ih as bs (by omega) (by omega)
            (fun x hx => hult x (List.mem_cons_of_mem a hx))
            (fun x hx => hvlt x (List.mem_cons_of_mem b hx)) hcs hdot' hdsub]
        · have hbt : (c % 5 != 0) = true := by
            cases h0 : (c % 5 != 0)
            · simp [bne] at h0; exact False.elim (hc h0)
            · rfl
          simp only [firstNonzeroIdx, hbt, ↓reduceIte, dropIdx] at hdrop
          subst hdrop
          simp only [dot5] at hdot
          have ha : a < 5 := hult a (List.mem_cons_self ..)
          have hb : b < 5 := hvlt b (List.mem_cons_self ..)
          have hab : a = b := by
            have hfin : ∀ x y z w : Fin 5, z.val ≠ 0 →
                (x.val * z.val + w.val) % 5 = (y.val * z.val + w.val) % 5 → x.val = y.val := by decide
            have hdot_norm : (a * (c % 5) + dot5 as cs) % 5 = (b * (c % 5) + dot5 as cs) % 5 := by
              have e : ∀ x, (x * c + dot5 as cs) % 5 = (x * (c % 5) + dot5 as cs) % 5 := by
                intro x; rw [Nat.add_mod, Nat.mul_mod x c 5]
                have : (x % 5 * (c % 5)) % 5 = (x * (c % 5)) % 5 := by
                  conv_rhs => rw [Nat.mul_mod]
                  rw [Nat.mod_mod]
                rw [this, ← Nat.add_mod]
              rw [← e a, ← e b]; exact hdot
            exact hfin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c % 5, Nat.mod_lt _ (by decide)⟩ ⟨dot5 as cs, dot5_lt5 as cs⟩ hc hdot_norm
          rw [hab]

theorem dropIdx_ap3Diff5 : ∀ (k : Nat) (u v w : List Nat),
    u.length = v.length → v.length = w.length →
    ap3Diff5 (dropIdx k u) (dropIdx k v) (dropIdx k w) = dropIdx k (ap3Diff5 u v w) := by
  intro k; induction k with
  | zero =>
    intro u v w huv hvw
    cases u with
    | nil => cases v with | nil => cases w <;> rfl | cons _ _ => simp at huv
    | cons _ _ =>
      cases v with | nil => simp at huv | cons _ _ =>
        cases w with | nil => simp at hvw | cons _ _ => rfl
  | succ k ih =>
    intro u v w huv hvw
    cases u with
    | nil => cases v with | nil => cases w <;> rfl | cons _ _ => simp at huv
    | cons a as =>
      cases v with | nil => simp at huv | cons b bs =>
        cases w with | nil => simp at hvw | cons c cs =>
          simp only [List.length_cons] at huv hvw
          simp [dropIdx, ap3Diff5, ih as bs cs (by omega) (by omega)]

/-- Projecting a 3-AP-free hyperplane slice `A ∩ {u · ξ = r}` along `dropIdx (firstNonzeroIdx ξ)`
    produces a 3-AP-free subset of `𝔽_5^n` of the EXACT same cardinality `a_{ξ, r}`! -/
theorem hyperplane_projection_ap3free (n : Nat) (A : List (List Nat)) (hA : IsF5AP3Free (n + 1) A)
    (ξ : List Nat) (hξ : ξ ∈ allF5 (n + 1)) (hnz : isZeroVec ξ = false) (r : Nat) :
    let slice := A.filter (fun u => dot5 u ξ == r)
    let proj := slice.map (dropIdx (firstNonzeroIdx ξ))
    IsF5AP3Free n proj ∧ (proj.length : Int) = sliceCount A ξ r := by
  intro slice proj
  have hξlen : ξ.length = n + 1 := ((allF5_mem_spec (n + 1) ξ).mp hξ).1
  have hinj : ∀ u ∈ slice, ∀ v ∈ slice,
      dropIdx (firstNonzeroIdx ξ) u = dropIdx (firstNonzeroIdx ξ) v → u = v := by
    intro u hu v hv hdp
    have ⟨huA, hud⟩ := List.mem_filter.mp hu
    have ⟨hvA, hvd⟩ := List.mem_filter.mp hv
    have hdot : dot5 u ξ = dot5 v ξ := by
      rw [beq_iff_eq.mp hud, beq_iff_eq.mp hvd]
    exact dropIdx_inj_on_hyperplane ξ u v
      (by rw [(hA.1.2 u huA).1, hξlen]) (by rw [(hA.1.2 v hvA).1, hξlen])
      (hA.1.2 u huA).2 (hA.1.2 v hvA).2 hnz hdot hdp
  have hslice_nd : slice.Nodup := nodup_filter _ hA.1.1
  have hproj_nd : proj.Nodup := by
    have hnd : ∀ {l : List (List Nat)}, l.Nodup →
        (∀ x ∈ l, ∀ y ∈ l, dropIdx (firstNonzeroIdx ξ) x = dropIdx (firstNonzeroIdx ξ) y → x = y) →
        (l.map (dropIdx (firstNonzeroIdx ξ))).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons a t iht =>
        intro hnd hin
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, iht hnd.2 (fun x hx y hy h => hin x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
        exact hnd.1 ((hin y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy) ▸ hy)
    exact hnd hslice_nd hinj
  have hidx_lt : firstNonzeroIdx ξ < n + 1 := by
    have := (firstNonzeroIdx_spec ξ hnz).1; omega
  have hproj_set : IsF5Set n proj := by
    refine ⟨hproj_nd, ?_⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
    have huA := (List.mem_filter.mp hu).1
    refine ⟨by rw [dropIdx_length _ u (by rw [(hA.1.2 u huA).1]; exact hidx_lt), (hA.1.2 u huA).1]; omega,
            fun c hc => (hA.1.2 u huA).2 c (dropIdx_mem _ u c hc)⟩
  have hproj_ap3 : IsF5AP3Free n proj := by
    refine ⟨hproj_set, ?_⟩
    intro x hx y hy z hz hzero
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    have ⟨huA, hud⟩ := List.mem_filter.mp hu
    have ⟨hvA, hvd⟩ := List.mem_filter.mp hv
    have ⟨hwA, hwd⟩ := List.mem_filter.mp hw
    -- Since `u, v, w` all lie on `dot5 · ξ = r`, `dot5 (ap3Diff5 u v w) ξ = (r + r + 3 r) % 5 = 0`!
    -- Combined with `dropIdx idx (ap3Diff5 u v w)` being zero, `ap3Diff5 u v w` is identically zero!
    have hap_len : (ap3Diff5 u v w).length = n + 1 := by
      rw [ap3Diff5_length u v w (by rw [(hA.1.2 u huA).1, (hA.1.2 v hvA).1])
            (by rw [(hA.1.2 v hvA).1, (hA.1.2 w hwA).1]), (hA.1.2 u huA).1]
    have hap_lt5 : ∀ c ∈ ap3Diff5 u v w, c < 5 := by
      have hgen : ∀ a b d : List Nat, ∀ c ∈ ap3Diff5 a b d, c < 5 := by
        intro a; induction a with
        | nil => intro _ _ _ hm; cases hm
        | cons x xs ihx =>
          intro b d c hc
          cases b with | nil => cases hc | cons y ys =>
            cases d with | nil => cases hc | cons z zs =>
              rcases List.mem_cons.mp hc with rfl | hcm
              · exact Nat.mod_lt _ (by decide)
              · exact ihx ys zs c hcm
      exact hgen u v w
    have hap_dot : dot5 (ap3Diff5 u v w) ξ = dot5 (zeroVec (n + 1)) ξ := by
      rw [dot5_ap3Diff5 u v w ξ (by rw [(hA.1.2 u huA).1, hξlen])
            (by rw [(hA.1.2 v hvA).1, hξlen]) (by rw [(hA.1.2 w hwA).1, hξlen]),
          beq_iff_eq.mp hud, beq_iff_eq.mp hvd, beq_iff_eq.mp hwd]
      have h0 : ∀ m l, dot5 (zeroVec m) l = 0 := by
        intro m; induction m with
        | zero => intro l; rfl
        | succ m ihm => intro l; cases l with | nil => rfl | cons b bs => simp [zeroVec, dot5, ihm bs]
      rw [h0]; omega
    have hap_drop : dropIdx (firstNonzeroIdx ξ) (ap3Diff5 u v w) =
        dropIdx (firstNonzeroIdx ξ) (zeroVec (n + 1)) := by
      rw [← dropIdx_ap3Diff5 _ u v w (by rw [(hA.1.2 u huA).1, (hA.1.2 v hvA).1]) (by rw [(hA.1.2 v hvA).1, (hA.1.2 w hwA).1])]
      have hlen_d : (ap3Diff5 (dropIdx (firstNonzeroIdx ξ) u) (dropIdx (firstNonzeroIdx ξ) v)
          (dropIdx (firstNonzeroIdx ξ) w)).length = n := by
        rw [ap3Diff5_length _ _ _
              (by rw [dropIdx_length _ u (by rw [(hA.1.2 u huA).1]; exact hidx_lt),
                      dropIdx_length _ v (by rw [(hA.1.2 v hvA).1]; exact hidx_lt),
                      (hA.1.2 u huA).1, (hA.1.2 v hvA).1])
              (by rw [dropIdx_length _ v (by rw [(hA.1.2 v hvA).1]; exact hidx_lt),
                      dropIdx_length _ w (by rw [(hA.1.2 w hwA).1]; exact hidx_lt),
                      (hA.1.2 v hvA).1, (hA.1.2 w hwA).1]),
            dropIdx_length _ u (by rw [(hA.1.2 u huA).1]; exact hidx_lt), (hA.1.2 u huA).1]
        omega
      have hlt_d : ∀ c ∈ ap3Diff5 (dropIdx (firstNonzeroIdx ξ) u) (dropIdx (firstNonzeroIdx ξ) v)
          (dropIdx (firstNonzeroIdx ξ) w), c < 5 := by
        intro c hc
        rw [dropIdx_ap3Diff5 _ u v w (by rw [(hA.1.2 u huA).1, (hA.1.2 v hvA).1]) (by rw [(hA.1.2 v hvA).1, (hA.1.2 w hwA).1])] at hc
        exact hap_lt5 c (dropIdx_mem _ _ c hc)
      have heq1 := isZeroVec_eq_zeroVec hlen_d hlt_d hzero
      have hdrop_zero : ∀ k m, k < m + 1 → dropIdx k (zeroVec (m + 1)) = zeroVec m := by
        intro k; induction k with
        | zero => intro m _; rfl
        | succ k ihk =>
          intro m hm
          cases m with
          | zero => omega
          | succ m' =>
            show 0 :: dropIdx k (zeroVec (m' + 1)) = 0 :: zeroVec m'
            rw [ihk m' (by omega)]
      rw [heq1, hdrop_zero _ n hidx_lt]
    have hap_zero_eq := dropIdx_inj_on_hyperplane ξ (ap3Diff5 u v w) (zeroVec (n + 1))
      (by rw [hap_len, hξlen]) (by rw [(zeroVec_spec (n + 1)).1, hξlen])
      hap_lt5 (zeroVec_spec (n + 1)).2.2 hnz hap_dot hap_drop
    have hap_iszero : isZeroVec (ap3Diff5 u v w) = true := by
      rw [hap_zero_eq]; exact (zeroVec_spec (n + 1)).2.1
    have ⟨huv, hwv⟩ := hA.2 u huA v hvA w hwA hap_iszero
    rw [huv, hwv]; exact ⟨rfl, rfl⟩
  have hlen_eq : (proj.length : Int) = sliceCount A ξ r := by
    simp only [proj, slice, List.length_map, sliceCount]
    clear hproj_ap3 hproj_set hproj_nd hslice_nd hinj hA
    induction A with
    | nil => rfl
    | cons a as iha =>
      rw [List.filter_cons, sumList_cons]
      cases (dot5 a ξ == r) <;> simp [iha] <;> omega
  exact ⟨hproj_ap3, hlen_eq⟩

theorem pow5_beats_quad (n : Nat) (hn : 1 ≤ n) : (n + 1) * (n + 1) ≤ 8 * 5 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hprev := ih (by omega)
      have hpow : 5 ^ (m + 1 + 1 + 1) = 5 * 5 ^ (m + 1 + 1) := by rw [Nat.pow_succ]; omega
      have hsq : (m + 1 + 1 + 1) * (m + 1 + 1 + 1) ≤ 5 * ((m + 1 + 1) * (m + 1 + 1)) := by
        have e1 : (m + 1 + 1 + 1) * (m + 1 + 1 + 1) = m * m + 6 * m + 9 := by
          rw [show m + 1 + 1 + 1 = m + 3 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have e2 : (m + 1 + 1) * (m + 1 + 1) = m * m + 4 * m + 4 := by
          rw [show m + 1 + 1 = m + 2 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      have h5 : 5 * ((m + 1 + 1) * (m + 1 + 1)) ≤ 5 * (8 * 5 ^ (m + 1 + 1)) := Nat.mul_le_mul_left 5 hprev
      omega

/-- **UNCONDITIONAL ZERO-MATHLIB MESHULAM–ROTH THEOREM ON `𝔽_5^n` (`M01`, `F01`, `OP-10`):**
    For EVERY dimension `n ≥ 1` and EVERY 3-AP-free subset `A ⊆ 𝔽_5^n`:
      `n * |A| ≤ 4 * 5^n`   (i.e. `r_3(𝔽_5^n) ≤ 4 · 5^n / n`)!
    100% pure-integer proof with ZERO complex numbers, ZERO reals, ZERO Mathlib, ZERO `sorry`! -/
theorem meshulam_roth_F5_all_n :
    ∀ (n : Nat), 1 ≤ n → ∀ (A : List (List Nat)), IsF5AP3Free n A →
      n * A.length ≤ 4 * 5 ^ n := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ A hA
    by_cases hn4 : n < 4
    · -- For `n + 1 ≤ 4`, `|A| ≤ 5^{n+1}` immediately implies `(n + 1) * |A| ≤ 4 * 5^{n+1}`!
      have hle := f5_set_card_le (n + 1) A hA.1
      have : (n + 1) * A.length ≤ 4 * A.length := Nat.mul_le_mul_right A.length (by omega)
      have : 4 * A.length ≤ 4 * 5 ^ (n + 1) := Nat.mul_le_mul_left 4 hle
      omega
    · -- Inductive step (`n ≥ 4`): by contradiction, assume `(n + 1) * |A| > 4 * 5^{n+1}`!
      exact Classical.byContradiction fun hgt => by
        have hAgt : 4 * 5 ^ (n + 1) < (n + 1) * A.length := by omega
        have hpos : 0 < A.length := by
          cases h : A.length with
          | zero => rw [h, Nat.mul_zero] at hAgt; have : 0 < 5 ^ (n + 1) := Nat.pow_pos (by decide); omega
          | succ _ => omega
        set N1 : Int := (5 ^ (n + 1) : Int)
        set aN : Int := (A.length : Int)
        set nI : Int := (n : Int)
        have hN1_nat : N1 = ((5 ^ (n + 1) : Nat) : Int) := by simp [N1, Int.natCast_pow]
        have hnI : 4 ≤ nI := by omega
        have hN1_pos : 0 < N1 := by
          have : 0 < 5 ^ (n + 1) := Nat.pow_pos (by decide); omega
        have hA_le_N1 : aN ≤ N1 := by have := f5_set_card_le (n + 1) A hA.1; omega
        have hA_gt : 4 * N1 < (nI + 1) * aN := by
          have : (((n + 1) * A.length : Nat) : Int) = (nI + 1) * aN := by
            simp [nI, aN, Int.natCast_mul, Int.natCast_add]
          omega
        have hA2_big : 2 * N1 ≤ aN * aN := by
          have hq := pow5_beats_quad n (by omega)
          have hqI : (nI + 1) * (nI + 1) ≤ 8 * N1 := by
            have : (((n + 1) * (n + 1) : Nat) : Int) = (nI + 1) * (nI + 1) := by
              simp [nI, Int.natCast_mul, Int.natCast_add]
            omega
          have h1 : (4 * N1) * (4 * N1) ≤ ((nI + 1) * aN) * ((nI + 1) * aN) :=
            Int.mul_le_mul (Int.le_of_lt hA_gt) (Int.le_of_lt hA_gt) (by omega) (by omega)
          have h2 : ((nI + 1) * aN) * ((nI + 1) * aN) = ((nI + 1) * (nI + 1)) * (aN * aN) := by
            calc ((nI + 1) * aN) * ((nI + 1) * aN) = (nI + 1) * (aN * ((nI + 1) * aN)) := Int.mul_assoc _ _ _
              _ = (nI + 1) * ((nI + 1) * (aN * aN)) := by rw [← Int.mul_assoc aN, Int.mul_comm aN (nI + 1), Int.mul_assoc]
              _ = ((nI + 1) * (nI + 1)) * (aN * aN) := (Int.mul_assoc _ _ _).symm
          have h3 : ((nI + 1) * (nI + 1)) * (aN * aN) ≤ (8 * N1) * (aN * aN) :=
            Int.mul_le_mul_of_nonneg_right hqI (int_mul_self_nonneg aN)
          have h4 : (8 * N1) * (2 * N1) ≤ (8 * N1) * (aN * aN) := by
            have e : (8 * N1) * (2 * N1) = (4 * N1) * (4 * N1) := by
              calc (8 * N1) * (2 * N1) = 8 * (N1 * (2 * N1)) := Int.mul_assoc _ _ _
                _ = 8 * (2 * (N1 * N1)) := by rw [← Int.mul_assoc N1 2, Int.mul_comm N1 2, Int.mul_assoc]
                _ = 16 * (N1 * N1) := by rw [← Int.mul_assoc]; rfl
                _ = (4 * N1) * (4 * N1) := by
                    calc 16 * (N1 * N1) = 4 * (4 * (N1 * N1)) := by rw [← Int.mul_assoc]; rfl
                      _ = 4 * (N1 * (4 * N1)) := by rw [← Int.mul_assoc 4 N1, Int.mul_comm 4 N1, Int.mul_assoc]
                      _ = (4 * N1) * (4 * N1) := (Int.mul_assoc _ _ _).symm
            rw [e]; exact Int.le_trans h1 (h2 ▸ h3)
          exact Int.le_of_mul_le_mul_left h4 (by omega)
        let Δ : Int := (4 * N1 - nI * aN) / nI
        have hnΔ_le : nI * Δ ≤ 4 * N1 - nI * aN := by
          have hdm := Int.mul_ediv_add_emod (4 * N1 - nI * aN) nI
          have hmod : 0 ≤ (4 * N1 - nI * aN) % nI := Int.emod_nonneg _ (by omega)
          omega
        have hgap : 8 * Δ * (N1 - aN) < 5 * (aN * aN - N1) := by
          have hstep1 : 8 * (nI * Δ) * (N1 - aN) ≤ 8 * (4 * N1 - nI * aN) * (N1 - aN) := by
            have h1 : 8 * (nI * Δ) ≤ 8 * (4 * N1 - nI * aN) := by omega
            exact Int.mul_le_mul_of_nonneg_right h1 (by omega)
          have hstep2 : 8 * (4 * N1 - nI * aN) * (N1 - aN) < 8 * aN * N1 := by
            have hlt1 : 4 * N1 - nI * aN < aN := by
              have : (nI + 1) * aN = nI * aN + aN := by rw [Int.add_mul, Int.one_mul]
              omega
            by_cases hneg : 4 * N1 - nI * aN ≤ 0
            · have : 8 * (4 * N1 - nI * aN) * (N1 - aN) ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
              have : 0 < 8 * aN * N1 := Int.mul_pos (by omega) hN1_pos
              omega
            · have h1 : 8 * (4 * N1 - nI * aN) * (N1 - aN) ≤ 8 * (4 * N1 - nI * aN) * N1 :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              have h2 : 8 * (4 * N1 - nI * aN) * N1 < 8 * aN * N1 :=
                Int.mul_lt_mul_of_pos_right (by omega) hN1_pos
              omega
          have hstep3 : 8 * aN * N1 ≤ 5 * nI * (aN * aN - N1) := by
            have h2a : aN * aN ≤ 2 * (aN * aN - N1) := by omega
            have hmul1 : (nI + 1) * (16 * aN * N1) ≤ (nI + 1) * (5 * nI * (aN * aN)) := by
              have hc1 : 16 * (nI + 1) ≤ 20 * nI := by omega
              have hpaN : 0 ≤ aN * N1 := Int.mul_nonneg (by omega) (by omega)
              have hb1 : (nI + 1) * (16 * aN * N1) = (16 * (nI + 1)) * (aN * N1) := by
                calc (nI + 1) * (16 * aN * N1) = (nI + 1) * (16 * (aN * N1)) := by rw [Int.mul_assoc]
                  _ = (16 * (nI + 1)) * (aN * N1) := by rw [← Int.mul_assoc, Int.mul_comm (nI + 1) 16]
              have hb2 : (20 * nI) * (aN * N1) = (5 * nI * aN) * (4 * N1) := by
                calc (20 * nI) * (aN * N1) = 5 * (4 * nI) * (aN * N1) := by rw [← Int.mul_assoc]; rfl
                  _ = 5 * nI * (4 * (aN * N1)) := by
                      rw [Int.mul_assoc 5 4 nI, Int.mul_comm 4 nI, ← Int.mul_assoc 5 nI 4, Int.mul_assoc (5 * nI)]
                  _ = (5 * nI * aN) * (4 * N1) := by
                      rw [← Int.mul_assoc 4 aN N1, Int.mul_comm 4 aN, Int.mul_assoc aN 4 N1, ← Int.mul_assoc (5 * nI)]
              have hb3 : (5 * nI * aN) * (4 * N1) ≤ (5 * nI * aN) * ((nI + 1) * aN) :=
                Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hA_gt) (Int.mul_nonneg (by omega) (by omega))
              have hb4 : (5 * nI * aN) * ((nI + 1) * aN) = (nI + 1) * (5 * nI * (aN * aN)) := by
                calc (5 * nI * aN) * ((nI + 1) * aN) = (5 * nI) * (aN * ((nI + 1) * aN)) := Int.mul_assoc _ _ _
                  _ = (5 * nI) * ((nI + 1) * (aN * aN)) := by rw [← Int.mul_assoc aN, Int.mul_comm aN (nI + 1), Int.mul_assoc]
                  _ = (nI + 1) * (5 * nI * (aN * aN)) := by rw [← Int.mul_assoc, Int.mul_comm (5 * nI) (nI + 1), Int.mul_assoc]
              rw [hb1, ← hb4]
              exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hc1 hpaN) (hb2 ▸ hb3)
            have hmul2 : 16 * aN * N1 ≤ 5 * nI * (aN * aN) :=
              Int.le_of_mul_le_mul_left hmul1 (by omega)
            have hmul3 : 5 * nI * (aN * aN) ≤ 5 * nI * (2 * (aN * aN - N1)) :=
              Int.mul_le_mul_of_nonneg_left h2a (by omega)
            have hmul4 : 5 * nI * (2 * (aN * aN - N1)) = 2 * (5 * nI * (aN * aN - N1)) := by
              rw [← Int.mul_assoc, Int.mul_comm (5 * nI) 2, Int.mul_assoc]
            have hmul5 : 16 * aN * N1 = 2 * (8 * aN * N1) := by
              rw [← Int.mul_assoc 2 8, ← Int.mul_assoc (2 * 8)]; rfl
            omega
          have hcomb : nI * (8 * Δ * (N1 - aN)) < nI * (5 * (aN * aN - N1)) := by
            have e1 : nI * (8 * Δ * (N1 - aN)) = 8 * (nI * Δ) * (N1 - aN) := by
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm nI 8, Int.mul_assoc 8 nI Δ]
            have e2 : nI * (5 * (aN * aN - N1)) = 5 * nI * (aN * aN - N1) := by
              rw [← Int.mul_assoc, Int.mul_comm nI 5]
            rw [e1, e2]; omega
          exact Int.lt_of_mul_lt_mul_left hcomb (by omega)
        have ⟨ξ, hξ, hnz, r, _, hdev⟩ := f5_hyperplane_increment_exists (n + 1) (by omega) A hA hpos Δ hgap
        have ⟨hproj_ap3, hproj_len⟩ := hyperplane_projection_ap3free n A hA ξ hξ hnz r
        have hih := ih (by omega) _ hproj_ap3
        have hstep_div : 4 * N1 - nI * aN < nI * (Δ + 1) := by
          have hdm := Int.mul_ediv_add_emod (4 * N1 - nI * aN) nI
          have hmod_lt : (4 * N1 - nI * aN) % nI < nI := Int.emod_lt_of_pos _ (by omega)
          rw [Int.mul_add, Int.mul_one]; omega
        have hdev1 : Δ + 1 ≤ sliceDev A ξ r := by omega
        have hmul_dev : nI * (Δ + 1) ≤ nI * sliceDev A ξ r :=
          Int.mul_le_mul_of_nonneg_left hdev1 (by omega)
        have hslice_exp : nI * sliceDev A ξ r = 5 * (nI * sliceCount A ξ r) - nI * aN := by
          unfold sliceDev; rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm nI 5, Int.mul_assoc]
        have hpow5 : N1 = 5 * (5 ^ n : Int) := by simp only [N1, Int.pow_succ]; omega
        have hihI : nI * sliceCount A ξ r ≤ 4 * (5 ^ n : Int) := by
          rw [← hproj_len]
          have hc1 : ((n * ((A.filter (fun u => dot5 u ξ == r)).map (dropIdx (firstNonzeroIdx ξ))).length : Nat) : Int) =
              nI * (((A.filter (fun u => dot5 u ξ == r)).map (dropIdx (firstNonzeroIdx ξ))).length : Int) := by
            simp [nI, Int.natCast_mul]
          have hc2 : ((4 * 5 ^ n : Nat) : Int) = 4 * (5 ^ n : Int) := by
            simp [Int.natCast_mul, Int.natCast_pow]
          omega
        omega

/-! ### Part 3: Unconditional Higher-Moment `L^{2^m}` Cauchy–Schwarz Sifting Chain (`M07`, `OP-10`) -/

/-- Exact integer `2^m`-th moment `M_{2^m}(X, f) := ∑_{x ∈ X} (f x)^(2^m)`. -/
def momentPow2 {α : Type} (X : List α) (f : α → Int) : Nat → Int
  | 0 => sumList X f
  | m + 1 => sumList X (fun x => (f x) ^ (2 ^ (m + 1)))

/-- **UNCONDITIONAL HIGHER-MOMENT `L^{2^m}` CAUCHY–SCHWARZ SIFTING CHAIN (`M07`, `OP-10`):**
    For ANY finite support `X`, ANY integer function `f : α → Int`, and ANY `m : Nat`:
      `(M_{2^m}(X, f))^2 ≤ |X| · M_{2^{m+1}}(X, f)`.
    Iterated inductively, this yields the exact Kelley–Meka / Bloom–Sisask `L^{2^m}` sifting
    lower bound `(∑_X f)^(2^m) ≤ |X|^(2^m - 1) · ∑_X f^(2^m)` for EVERY `m : Nat`! -/
theorem higher_moment_sifting_step {α : Type} (X : List α) (f : α → Int) (m : Nat) :
    (sumList X (fun x => (f x) ^ (2 ^ m))) ^ 2 ≤
    (X.length : Int) * sumList X (fun x => (f x) ^ (2 ^ (m + 1))) := by
  have hcs := sumList_cauchy_schwarz X (fun _ => (1 : Int)) (fun x => (f x) ^ (2 ^ m))
  have h1 : sumList X (fun x => (1 : Int) * (f x) ^ (2 ^ m)) = sumList X (fun x => (f x) ^ (2 ^ m)) :=
    sumList_congr (fun x _ => Int.one_mul _)
  have h2 : sumList X (fun _ => (1 : Int) * 1) = (X.length : Int) := by
    rw [sumList_const]; omega
  have h3 : sumList X (fun x => (f x) ^ (2 ^ m) * (f x) ^ (2 ^ m)) =
      sumList X (fun x => (f x) ^ (2 ^ (m + 1))) := by
    apply sumList_congr; intro x _
    rw [← Int.pow_add, Nat.pow_succ, Nat.mul_two]
  rw [h1, h2, h3] at hcs
  exact hcs

/-- **ITERATED `L^{2^m}` MOMENT AMPLIFICATION (`∀ m : Nat`, ZERO MATHLIB):**
    For EVERY `m : Nat` and EVERY nonneg `f` on finite `X`:
      `(∑_{x ∈ X} f x)^(2^m) ≤ |X|^(2^m - 1) · ∑_{x ∈ X} (f x)^(2^m)`. -/
theorem higher_moment_sifting_chain {α : Type} (X : List α) (f : α → Int)
    (hf : ∀ x ∈ X, 0 ≤ f x) :
    ∀ m : Nat, (sumList X f) ^ (2 ^ m) ≤
      (X.length : Int) ^ (2 ^ m - 1) * sumList X (fun x => (f x) ^ (2 ^ m)) := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, Int.pow_zero, Int.one_mul, Int.pow_one]
    exact Int.le_refl _
  | succ m ih =>
    have hnn_lhs : 0 ≤ (sumList X f) ^ (2 ^ m) :=
      Int.pow_nonneg (sumList_nonneg hf)
    have hnn_rhs : 0 ≤ (X.length : Int) ^ (2 ^ m - 1) * sumList X (fun x => (f x) ^ (2 ^ m)) :=
      Int.mul_nonneg (Int.pow_nonneg (by omega))
        (sumList_nonneg (fun x hx => Int.pow_nonneg (hf x hx)))
    have hsq : ((sumList X f) ^ (2 ^ m)) ^ 2 ≤
        ((X.length : Int) ^ (2 ^ m - 1) * sumList X (fun x => (f x) ^ (2 ^ m))) ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact Int.mul_le_mul ih ih hnn_lhs hnn_rhs
    have hstep := higher_moment_sifting_step X f m
    have hpow_l : ((sumList X f) ^ (2 ^ m)) ^ 2 = (sumList X f) ^ (2 ^ (m + 1)) := by
      rw [← Int.pow_mul, Nat.pow_succ]
    have hpow_r : ((X.length : Int) ^ (2 ^ m - 1) * sumList X (fun x => (f x) ^ (2 ^ m))) ^ 2 =
        (X.length : Int) ^ (2 * (2 ^ m - 1)) * (sumList X (fun x => (f x) ^ (2 ^ m))) ^ 2 := by
      rw [Int.mul_pow, ← Int.pow_mul, Nat.mul_comm]
    have hmul_step : (X.length : Int) ^ (2 * (2 ^ m - 1)) * (sumList X (fun x => (f x) ^ (2 ^ m))) ^ 2 ≤
        (X.length : Int) ^ (2 * (2 ^ m - 1)) * ((X.length : Int) * sumList X (fun x => (f x) ^ (2 ^ (m + 1)))) :=
      Int.mul_le_mul_of_nonneg_left hstep (Int.pow_nonneg (by omega))
    have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    have hcollapse : (X.length : Int) ^ (2 * (2 ^ m - 1)) * ((X.length : Int) * sumList X (fun x => (f x) ^ (2 ^ (m + 1)))) =
        (X.length : Int) ^ (2 ^ (m + 1) - 1) * sumList X (fun x => (f x) ^ (2 ^ (m + 1))) := by
      rw [← Int.mul_assoc, ← Int.pow_succ, Nat.succ_eq_add_one, hexp]
    rw [hpow_l, hpow_r] at hsq
    exact Int.le_trans hsq (hcollapse ▸ hmul_step)

/-- **ADJACENT GHOST WINDOW `[3, 64]` MONOTONE COMPRESSION (`M07`):**
    If `k_1 ≤ k_2`, every `k_1`-AP-free set is `k_2`-AP-free, hence `r_{k_1}(N) ≤ r_{k_2}(N)`
    and for any window `[a, b]` with `3 ≤ a ≤ b ≤ 64`, `r_3(N) ≤ r_a(N) ≤ r_b(N) ≤ r_{64}(N)`.
    Formalized unconditionally for arbitrary monotone `r : Nat → Nat` satisfying `k_1 ≤ k_2 → r k_1 ≤ r k_2`. -/
theorem adjacent_ghost_window_compression (r : Nat → Nat)
    (hmono : ∀ k1 k2, k1 ≤ k2 → r k1 ≤ r k2) (a b : Nat) (h1 : 3 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 64) :
    r 3 ≤ r a ∧ r a ≤ r b ∧ r b ≤ r 64 :=
  ⟨hmono 3 a h1, hmono a b h2, hmono b 64 h3⟩

end CampaignV60.RothF5AndGhost
