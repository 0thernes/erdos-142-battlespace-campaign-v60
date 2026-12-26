/-
SPDX-License-Identifier: Apache-2.0

Pass from raw pair and triple counts to the centred identities used in
Scope.bound_of_controlled_slices. Geometric incidence counts are inputs.
-/
import CampaignV60.Scope

namespace CampaignV60.RawMoments

open QuantitativeRothAllPrime

def centred (p : Nat) (a : Int) (f : Nat → Int) (i : Nat) : Int := (p : Int) * f i - a

def pair (p : Nat) (f g : Nat → Int) : Int := sumFin p fun i => f i * g i

def triple (p : Nat) (f : Nat → Int) : Int :=
  sumFin p fun r => sumFin p fun s => f r * f s * f ((2*s+p-r) % p)

private theorem mass_zero (p : Nat) (a : Int) (f : Nat → Int) (hf : sumFin p f = a) :
    sumFin p (centred p a f) = 0 := by
  unfold centred
  rw [sumFin_sub, sumFin_mul_left, sumFin_const, hf, Int.sub_self]

theorem centred_pair (p : Nat) (a : Int) (f g : Nat → Int)
    (hf : sumFin p f = a) (hg : sumFin p g = a) :
    pair p (centred p a f) (centred p a g) =
      (p : Int) * (p : Int) * pair p f g - (p : Int) * a * a := by
  have h := mass_zero p a g hg
  unfold pair
  calc
    _ = sumFin p (fun i => (p : Int) * ((p : Int) * (f i * g i) - a * f i)
           - a * centred p a g i) := by
      apply sumFin_congr
      intro i _
      unfold centred
      grind
    _ = _ := by
      rw [sumFin_sub, sumFin_mul_left, sumFin_sub, sumFin_mul_left, sumFin_mul_left,
        sumFin_mul_left, h, hf]
      grind

private theorem reflect_sum (p s : Nat) (hs : s < p) (g : Nat → Int) :
    sumFin p (fun r => g ((2*s+p-r)%p)) = sumFin p g := by
  have hp : 0 < p := by omega
  let f := fun r => (2*s+p-r)%p
  have lt : ∀ i < p, f i < p := fun _ _ => Nat.mod_lt _ hp
  have inv : ∀ i < p, f (f i) = i := by
    intro i hi
    dsimp only [f]
    by_cases h : 2*s+p-i < p
    · rw [Nat.mod_eq_of_lt h, show 2*s+p-(2*s+p-i) = i by omega, Nat.mod_eq_of_lt hi]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
    by_cases k : 2*s+p-i-p < p
    · rw [Nat.mod_eq_of_lt k, show 2*s+p-(2*s+p-i-p) = i+p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt k), Nat.mod_eq_of_lt (show 2*s+p-i-p-p < p by omega),
      show 2*s+p-(2*s+p-i-p-p) = i+p+p by omega, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  exact sumFin_bijection p g f f lt lt inv inv

private theorem vanish (p : Nat) (d : Nat → Int) (h : sumFin p d = 0) :
    sumFin p (fun r => sumFin p fun s => d s * d ((2*s+p-r)%p)) = 0 := by
  rw [sumFin_swap p p (fun r s => d s * d ((2*s+p-r)%p))]
  calc
    _ = sumFin p (fun _ => 0) := by
      apply sumFin_congr
      intro s hs
      rw [sumFin_mul_left, reflect_sum p s hs, h, Int.mul_zero]
    _ = 0 := by rw [sumFin_const, Int.mul_zero]

theorem centred_triple (p : Nat) (ho : p % 2 = 1) (a : Int) (f : Nat → Int)
    (hf : sumFin p f = a) :
    triple p (centred p a f) =
      (p : Int) * p * p * triple p f - (p : Int) * p * a * a * a := by
  let d := centred p a f
  let col := fun r s => (2*s+p-r)%p
  let conv := fun (g : Nat → Int) r => pair p g (fun s => g (col r s))
  have hz : sumFin p (conv d) = 0 := vanish p d (mass_zero p a f hf)
  have key : ∀ r < p, conv d r = (p : Int) * p * conv f r - (p : Int) * a * a := by
    intro r hr
    exact centred_pair p a f (fun s => f (col r s)) hf ((odd_3ap_bijection_sum p r ho hr f).trans hf)
  have unfoldT (g : Nat → Int) :
      triple p g = sumFin p (fun r => g r * conv g r) := by
    apply sumFin_congr
    intro r _
    unfold conv pair
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro s _
    exact Int.mul_assoc _ _ _
  rw [unfoldT, unfoldT]
  calc
    _ = sumFin p (fun r => (p : Int)*p*p*(f r * conv f r)
        - (p : Int)*p*a*a*f r - a * conv d r) := by
      apply sumFin_congr
      intro r hr
      change ((p : Int) * f r - a) * conv d r = _
      rw [key r hr]
      grind
    _ = _ := by
      rw [sumFin_sub, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, hf, hz]
      grind

/-- The first term counts zero difference vectors. The second counts the
    other ordered tuples killed by a nonzero functional. -/
def incidence (p n a : Nat) (total : Int) : Int :=
  ((p : Int)^n - 1) * a + ((p : Int)^(n-1) - 1) * (total - a)

def row (c : Nat → Nat → Nat) (j i : Nat) : Int := c j i

/-- Uncentred data from counting pairs with equal image and triples whose
    images form progressions. No Fourier or centred identity is required. -/
structure Counts (p n a : Nat) where
  c : Nat → Nat → Nat
  mass : ∀ j < p^n - 1, sumFin p (row c j) = (a : Int)
  pairs : sumFin (p^n - 1) (fun j => pair p (row c j) (row c j)) =
    incidence p n a ((a : Int) * a)
  triples : sumFin (p^n - 1) (fun j => triple p (row c j)) =
    incidence p n a ((a : Int) * a * a)

private theorem count_cast {p n : Nat} (hp : 3 ≤ p) :
    ((p^n - 1 : Nat) : Int) = (p : Int)^n - 1 := by
  have h : 1 ≤ p^n := Nat.pow_pos (by omega)
  rw [Int.ofNat_sub h, Int.natCast_pow]
  rfl

private theorem dimension {p n : Nat} (hn : 1 ≤ n) :
    (p : Int)^n = (p : Int)^(n-1) * p := by
  cases n with
  | zero => omega
  | succ k => exact Int.pow_succ _ _

theorem parseval_of_counts {p n a : Nat} (hp : 3 ≤ p) (hn : 1 ≤ n) (t : Counts p n a) :
    sumFin (p^n - 1) (fun j => pair p (centred p a (row t.c j)) (centred p a (row t.c j))) =
      (p : Int) * ((p : Int) - 1) * a * ((p : Int)^n - a) := by
  calc
    _ = sumFin (p^n - 1) (fun j => (p : Int)*p*pair p (row t.c j) (row t.c j)
        - (p : Int)*a*a) := by
      apply sumFin_congr
      intro j hj
      exact centred_pair p a _ _ (t.mass j hj) (t.mass j hj)
    _ = _ := by
      rw [sumFin_sub, sumFin_mul_left, t.pairs, sumFin_const, count_cast hp]
      unfold incidence
      rw [dimension (p := p) hn]
      grind

theorem energy_of_counts {p n a : Nat} (hp : 3 ≤ p) (hn : 1 ≤ n) (ho : p % 2 = 1)
    (t : Counts p n a) :
    sumFin (p^n - 1) (fun j => -(triple p (centred p a (row t.c j)))) =
      (p : Int)*p*((p : Int)-1)*a*((a : Int)*a-(p : Int)^n) := by
  calc
    _ = sumFin (p^n - 1) (fun j => (p : Int)*p*a*a*a - (p : Int)*p*p*triple p (row t.c j)) := by
      apply sumFin_congr
      intro j hj
      rw [centred_triple p ho a _ (t.mass j hj)]
      omega
    _ = _ := by
      rw [sumFin_sub, sumFin_const, sumFin_mul_left, t.triples, count_cast hp]
      unfold incidence
      rw [dimension (p := p) hn]
      grind

/-- Conversion keeping the exact table and cardinality, so slice bounds
    transfer by definitional equality. -/
def toSystem {p n a : Nat} (hp : 3 ≤ p) (hn : 1 ≤ n) (ho : p % 2 = 1)
    (ha : a ≤ p^n) (t : Counts p n a) : FpHyperplaneSystem p n where
  hodd := ho
  hp3 := hp
  cardA := a
  hcard_le := ha
  slice := t.c
  hslice_sum := t.mass
  hparseval := parseval_of_counts hp hn t
  h3ap_free_energy := energy_of_counts hp hn ho t

/-- Meshulam–Roth induction with uncentred counts as the only moment inputs. -/
theorem bound_of_counts (p : Nat) (hp : 3 ≤ p) (ho : p % 2 = 1) (R : Nat → Nat)
    (hsize : ∀ n, 1 ≤ n → R n < p^n)
    (hc : ∀ n, 1 ≤ n → 0 < R n →
      ∃ t : Counts p n (R n), ∀ j < p^n - 1, ∀ r < p, t.c j r ≤ R (n-1)) :
    ∀ n, n * R n ≤ 4 * p^n := by
  apply Scope.bound_of_controlled_slices p hp R hsize
  intro n hn hpos
  obtain ⟨t, h⟩ := hc n hn hpos
  exact ⟨toSystem hp hn ho (Nat.le_of_lt (hsize n hn)) t, rfl, h⟩

/-- Eight nonzero linear forms on the four points (0,0), (1,0),
    (0,1), (1,1) over the field with three elements. -/
def squareImage (j x : Nat) : Nat :=
  (((j+1)%3)*(x%2) + ((j+1)/3)*(x/2))%3

def squareSlice (j r : Nat) : Nat :=
  ((List.range 4).filter (fun x => squareImage j x == r)).length

def squareCounts : Counts 3 2 4 where
  c := squareSlice
  mass := by
    intro j hj
    have h : ∀ i : Fin 8, sumFin 3 (row squareSlice i) = 4 := by decide +kernel
    exact h ⟨j, hj⟩
  pairs := by decide +kernel
  triples := by decide +kernel

/-- A nonempty proper instance whose slice cap is attained. -/
theorem square_profile :
    ∃ t : FpHyperplaneSystem 3 2, t.cardA = 4 ∧ t.slice = squareSlice ∧
      (∀ j < 8, ∀ r < 3, t.slice j r ≤ 2) ∧ t.slice 0 0 = 2 := by
  refine ⟨toSystem (by decide) (by decide) (by decide) (by decide) squareCounts, rfl, rfl, ?_, rfl⟩
  intro j hj r hr
  have h : ∀ i : Fin 8, ∀ k : Fin 3, squareSlice i k ≤ 2 := by decide +kernel
  exact h ⟨j, hj⟩ ⟨r, hr⟩

end CampaignV60.RawMoments
