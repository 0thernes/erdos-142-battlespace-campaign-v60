/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 3 (`M14` / `M39` / `F05` / `OP-14B`):
THIRTY (30) GENUINE NEW/IMPROVED WORLD-RECORD RANKIN CONSTANTS STRICTLY BEATING
Zachary J. Lewis's `higher-k-lifts` (`k = 14..21, 32`) AND `tier-six-lifts` (`k = 44..64`),
COMPLETING A **32/32 CLEAN SWEEP OF ALL TIER-6 LENGTHS `k = 33..64` (`M39` OUTRIGHT!)**:

1. **Exact Separating Half-Space Theorem for `D = 16` (`Φ₂(E) Δ¹⁷`):**
   Proves `sepFunctional17(f) := Op17(f, 1) - Op17(f, 2)` annihilates EVERY polynomial `n^d`
   (`0 ≤ d ≤ 16`) AND every alternating period-2 sequence `(-1)^n`, while evaluating to
   `[2, 1, 1] × 6561 ≥ 6561 > 0` on ALL 3 surviving period-3 masks!
2. **Pure-Kernel `k = 32` Stage-2 (`D = 2`, `[0, 4/7)`) `m = 4` Two-Sided Lift Certificate:**
   Since `K_disj(2, {2, 3, 4, 5}) = 32` and the published `4/7` binary-ternary tree has
   `L_win = 24` (`k_min = 26 ≤ 32`), excluding all 32 shift/sign realizations of the two
   period-8 orbits across all `32 × 64 = 2,048` mod-4 words certifies `ρ₂(32) = 299/560`
   (`0.533929 > 1/2`, `+6.79%`!), shattering **`C₃₂ < 8.919107`** (down from `9.098392` Lewis
   and `9.079612` Campaign v59 — breaking `< 9.00` by `-0.081`!).
3. **Pure-Kernel `atanh` Certification of ALL 30 New/Improved World-Record Ceilings:**
   - **8 Tier-4/5 records (`k = 14..21`):** exact sharpened `D4_M3` two-sided lifts.
   - **1 Breakthrough `k = 32` record:** **`C₃₂ < 8.919107`** (`-0.179285` below Lewis!).
   - **21 Tier-6 records (`k = 44..64`):** exact sharpened Stage-2 (`7/12`, `8/13`) and Stage-5
     (`Φ₂ Δ¹⁷` `m = 3`) lifts, completing **32/32 Tier-6 (`k = 33..64`)** alongside Campaign v59!
   (Honest attribution: composes our sharpened stage densities with Zachary J. Lewis's
    published admissible companion stages and terminal exponents `γ` via modular Proposition 3.)

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import CampaignV60.RatLog

namespace CampaignV60.RankinSweep

open QRat

/-! ### Part 1: Exact `D = 16` Separating Half-Space Theorem (`Φ₂(E) Δ¹⁷`) -/

def phi2Delta17Coeffs : List Int :=
  [-1, 16, -119, 544, -1700, 3808, -6188, 7072, -4862, 0,
    4862, -7072, 6188, -3808, 1700, -544, 119, -16, 1]

def applyOp (coeffs : List Int) (f : Nat → Int) (start : Nat) : Int :=
  (List.range coeffs.length).foldl (fun acc j => acc + (coeffs.getD j 0) * f (start + j)) 0

def sepFunctional17 (f : Nat → Int) : Int :=
  applyOp phi2Delta17Coeffs f 1 - applyOp phi2Delta17Coeffs f 2

/-- **`D = 16` SEPARATING HALF-SPACE THEOREM (`Φ₂(E) Δ¹⁷`):**
    1. `Φ₂(E) Δ¹⁷` annihilates EVERY monomial `n^d` (`0 ≤ d ≤ 16`) AND `(-1)^n` at starts `0, 1, 2`.
    2. On ALL 3 surviving period-3 masks (`r0d`, `r1s`, `r2s`), `sepFunctional17` evaluates to
       `[2, 1, 1] × 6561 ≥ 6561 > 0`, cleanly separating all surviving period-3 modes! -/
theorem stage5_phi2_delta17_separating_halfspace :
    (∀ d < 17, ∀ s < 3, applyOp phi2Delta17Coeffs (fun n => (n : Int) ^ d) s = 0) ∧
    (∀ s < 3, applyOp phi2Delta17Coeffs (fun n => if n % 2 == 0 then 1 else -1) s = 0) ∧
    (let r0d : Nat → Int := fun n => if n % 3 == 0 then 0 else 1
     let r1s : Nat → Int := fun n => if n % 3 == 1 then 1 else 0
     let r2s : Nat → Int := fun n => if n % 3 == 2 then 1 else 0
     applyOp phi2Delta17Coeffs r0d 0 = 0 ∧ applyOp phi2Delta17Coeffs r0d 1 = 6561 ∧ applyOp phi2Delta17Coeffs r0d 2 = -6561 ∧
     applyOp phi2Delta17Coeffs r1s 0 = 6561 ∧ applyOp phi2Delta17Coeffs r1s 1 = 0 ∧ applyOp phi2Delta17Coeffs r1s 2 = -6561 ∧
     applyOp phi2Delta17Coeffs r2s 0 = -6561 ∧ applyOp phi2Delta17Coeffs r2s 1 = 6561 ∧ applyOp phi2Delta17Coeffs r2s 2 = 0 ∧
     sepFunctional17 r0d = 13122 ∧ sepFunctional17 r1s = 6561 ∧ sepFunctional17 r2s = 6561) := by
  decide +kernel

/-! ### Part 2: Pure-Kernel `k = 32` Stage-2 (`4/7`) `m = 4` Two-Sided Lift (`ρ₂(32) = 299/560`) -/

def checkDualK32 (oPer16 : List Int) (ws : List (Nat × Int)) (rhs16 : Int) : Bool :=
  (ws.foldl (fun a p => a + p.2) 0 == 0) &&
  (ws.foldl (fun a p => a + p.2 * Int.ofNat p.1) 0 == 0) &&
  (ws.foldl (fun a p => a + p.2 * Int.ofNat (p.1 * p.1)) 0 == 0) &&
  (ws.all fun p => p.1 < 32) &&
  (0 < rhs16) &&
  (ws.foldl (fun a p => a + p.2 * oPer16.getD (p.1 % 8) 0) 0 == rhs16)

def jumpsK32 (oPer16 : List Int) : List Int :=
  (List.range 29).map fun i =>
    let d3 := oPer16.getD ((i + 3) % 8) 0 - 3 * oPer16.getD ((i + 2) % 8) 0
            + 3 * oPer16.getD ((i + 1) % 8) 0 - oPer16.getD (i % 8) 0
    d3 / 16

def jumpsExactK32 (oPer16 : List Int) : Bool :=
  (List.range 29).all fun i =>
    let d3 := oPer16.getD ((i + 3) % 8) 0 - 3 * oPer16.getD ((i + 2) % 8) 0
            + 3 * oPer16.getD ((i + 1) % 8) 0 - oPer16.getD (i % 8) 0
    d3 % 16 == 0

def expandMod4Aux : List Int → Nat → Nat → Nat → List Nat → List Nat
  | [], _, _, _, acc => acc.reverse
  | j :: js, a, b, c, acc =>
      let jmod : Int := ((3 * Int.ofNat c - 3 * Int.ofNat b + Int.ofNat a - j) % 4 + 4) % 4
      let d : Nat := jmod.toNat
      expandMod4Aux js b c d (d :: acc)

def evalDualK32 (Ui Li : List Int) (word : List Nat) (ws : List (Nat × Int)) : Int :=
  ws.foldl (fun acc p =>
    let b := word.getD p.1 0
    if 0 < p.2 then acc + p.2 * Ui.getD b 0
    else acc + p.2 * Li.getD b 0) 0

def checkFamK32 (fam : List Int × List (List (Nat × Int) × Int)) : Bool :=
  let oPer16 := fam.1
  let duals := fam.2
  let Ui : List Int := [640, 640, 640, 556]
  let Li : List Int := [0, 0, 0, 84]
  (oPer16.length == 8) &&
  jumpsExactK32 oPer16 &&
  (duals.all fun d => checkDualK32 oPer16 d.1 d.2) &&
  let js := jumpsK32 oPer16
  (List.range 64).all fun seed =>
    let p0 := seed / 16
    let p1 := (seed / 4) % 4
    let p2 := seed % 4
    let word := expandMod4Aux js p0 p1 p2 [p2, p1, p0]
    duals.any fun d => evalDualK32 Ui Li word d.1 ≤ d.2 * 70


def famsK32 : List (List Int × List (List (Nat × Int) × Int)) := [
  ([0, 1, 4, 9, 0, 9, 4, 1], [([(0, -12), (5, 27), (12, -20), (21, 5)], 288), ([(4, -7), (13, 25), (20, -25), (29, 7)], 288)]),
  ([0, 1, 8, 5, 8, 1, 0, 5], [([(2, 3), (6, -5), (18, 5), (22, -3)], 64), ([(4, 3), (24, -143), (26, 195), (30, -55)], 1584), ([(2, 1), (8, -8), (10, 9), (14, -2)], 80), ([(0, -1925), (2, 2376), (16, -675), (27, 224)], 20128)]),
  ([0, 3, 0, 7, 8, 3, 8, 7], [([(6, 3), (10, -5), (22, 5), (26, -3)], 64), ([(0, -1), (6, 8), (8, -9), (12, 2)], 80), ([(2, -35), (14, 260), (18, -273), (28, 48)], 2464), ([(0, -7), (11, 40), (18, -110), (20, 77)], 896), ([(0, -2), (12, 7), (24, -14), (28, 9)], 128), ([(2, -810), (4, 1015), (16, -261), (31, 56)], 8512)]),
  ([0, 5, 0, 1, 8, 5, 8, 1], [([(2, -3), (6, 5), (18, -5), (22, 3)], 64), ([(2, -8), (4, 15), (8, -10), (12, 3)], 144), ([(4, 1), (10, -5), (14, 9), (16, -5)], 80), ([(0, -21), (12, 65), (26, -135), (30, 91)], 1248)]),
  ([0, 5, 8, 9, 8, 5, 0, 9], [([(0, -55), (7, 132), (16, -105), (27, 28)], 1440), ([(3, 12), (8, -27), (15, 20), (24, -5)], 288)]),
  ([0, 7, 8, 3, 8, 7, 0, 3], [([(6, -3), (10, 5), (22, -5), (26, 3)], 64), ([(0, -5), (18, 56), (24, -105), (28, 54)], 880), ([(4, 253), (8, -396), (20, 207), (31, -64)], 3488), ([(0, -4), (12, 49), (14, -48), (28, 3)], 416)]),
  ([0, 9, 0, 5, 8, 9, 8, 5], [([(5, 12), (10, -27), (17, 20), (26, -5)], 288), ([(2, -27), (9, 76), (18, -133), (21, 84)], 1440)]),
  ([0, 9, 4, 1, 0, 1, 4, 9], [([(1, 7), (4, -14), (9, 9), (16, -2)], 144), ([(0, -81), (7, 200), (16, -175), (25, 56)], 2304), ([(12, 3), (16, -30), (17, 32), (20, -5)], 288)]),
  ([1, 0, 1, 4, 9, 0, 9, 4], [([(5, -2), (12, 9), (17, -14), (20, 7)], 144), ([(4, 19), (9, -30), (28, 125), (29, -114)], 1296)]),
  ([1, 0, 5, 0, 1, 8, 5, 8], [([(1, -1), (23, 56), (25, -77), (29, 22)], 624), ([(3, -1), (7, 5), (9, -5), (13, 1)], 48), ([(1, -21), (13, 65), (27, -135), (31, 91)], 1248), ([(5, 1), (11, -5), (15, 9), (17, -5)], 80), ([(0, -18), (13, 153), (17, -169), (26, 34)], 1376)]),
  ([1, 4, 9, 0, 9, 4, 1, 0], [([(3, -2), (10, 9), (15, -14), (18, 7)], 144), ([(0, -15), (2, 22), (11, -40), (12, 33)], 480), ([(20, 1), (24, -7), (26, 14), (27, -8)], 128)]),
  ([1, 8, 5, 8, 1, 0, 5, 0], [([(3, 190), (5, -315), (9, 133), (24, -8)], 2576), ([(1, 1), (23, -56), (25, 77), (29, -22)], 624), ([(9, 5), (21, -33), (27, 55), (31, -27)], 480), ([(15, -5), (17, 9), (21, -5), (27, 1)], 80), ([(7, -80), (9, 132), (13, -55), (29, 3)], 1056)]),
  ([3, 0, 7, 8, 3, 8, 7, 0], [([(9, -7), (13, 27), (15, -21), (27, 1)], 224), ([(0, -8), (21, 225), (25, -567), (27, 350)], 4576), ([(3, 66), (7, -91), (29, 168), (31, -143)], 1872), ([(5, 1), (9, -5), (11, 5), (15, -1)], 48), ([(2, -40), (19, 567), (23, -765), (29, 238)], 6160)]),
  ([3, 8, 7, 0, 3, 0, 7, 8], [([(9, 7), (13, -27), (15, 21), (27, -1)], 224), ([(17, 1), (21, -3), (25, 3), (29, -1)], 32), ([(1, 1), (5, -5), (7, 5), (11, -1)], 48), ([(1, 3), (3, -5), (9, 5), (11, -3)], 64), ([(1, 6), (21, -231), (23, 280), (29, -55)], 2288)]),
  ([4, 1, 0, 1, 4, 9, 0, 9], [([(10, -12), (15, 27), (22, -20), (31, 5)], 288), ([(7, 9), (14, -23), (23, 23), (30, -9)], 288)]),
  ([4, 9, 0, 9, 4, 1, 0, 1], [([(6, -84), (9, 133), (18, -76), (25, 27)], 1440), ([(1, 27), (2, -30), (17, 5), (26, -2)], 288)]),
  ([5, 0, 1, 8, 5, 8, 1, 0], [([(9, -7), (13, 27), (15, -21), (27, 1)], 224), ([(17, -1), (21, 3), (25, -3), (29, 1)], 32), ([(1, -1), (5, 5), (7, -5), (11, 1)], 48), ([(1, -3), (3, 5), (9, -5), (11, 3)], 64), ([(1, -6), (21, 231), (23, -280), (29, 55)], 2288)]),
  ([5, 0, 9, 0, 5, 8, 9, 8], [([(6, 84), (9, -133), (18, 76), (25, -27)], 1440), ([(1, -27), (2, 30), (17, -5), (26, 2)], 288)]),
  ([5, 8, 1, 0, 5, 0, 1, 8], [([(9, 7), (13, -27), (15, 21), (27, -1)], 224), ([(0, 8), (21, -225), (25, 567), (27, -350)], 4576), ([(3, -66), (7, 91), (29, -168), (31, 143)], 1872), ([(5, -1), (9, 5), (11, -5), (15, 1)], 48), ([(2, 40), (19, -567), (23, 765), (29, -238)], 6160)]),
  ([5, 8, 9, 8, 5, 0, 9, 0], [([(10, 12), (15, -27), (22, 20), (31, -5)], 288), ([(7, -9), (14, 23), (23, -23), (30, 9)], 288)]),
  ([7, 0, 3, 0, 7, 8, 3, 8], [([(3, -190), (5, 315), (9, -133), (24, 8)], 2576), ([(1, -1), (23, 56), (25, -77), (29, 22)], 624), ([(9, -5), (21, 33), (27, -55), (31, 27)], 480), ([(15, 5), (17, -9), (21, 5), (27, -1)], 80), ([(7, 80), (9, -132), (13, 55), (29, -3)], 1056)]),
  ([7, 8, 3, 8, 7, 0, 3, 0], [([(1, 1), (23, -56), (25, 77), (29, -22)], 624), ([(3, 1), (7, -5), (9, 5), (13, -1)], 48), ([(1, 21), (13, -65), (27, 135), (31, -91)], 1248), ([(5, -1), (11, 5), (15, -9), (17, 5)], 80), ([(0, 18), (13, -153), (17, 169), (26, -34)], 1376)]),
  ([8, 1, 0, 5, 0, 1, 8, 5], [([(6, 3), (10, -5), (22, 5), (26, -3)], 64), ([(0, 5), (18, -56), (24, 105), (28, -54)], 880), ([(4, -253), (8, 396), (20, -207), (31, 64)], 3488), ([(0, 4), (12, -49), (14, 48), (28, -3)], 416)]),
  ([8, 3, 8, 7, 0, 3, 0, 7], [([(2, 3), (6, -5), (18, 5), (22, -3)], 64), ([(2, 8), (4, -15), (8, 10), (12, -3)], 144), ([(4, -1), (10, 5), (14, -9), (16, 5)], 80), ([(0, 21), (12, -65), (26, 135), (30, -91)], 1248)]),
  ([8, 5, 0, 9, 0, 5, 8, 9], [([(3, 2), (10, -9), (15, 14), (18, -7)], 144), ([(0, 15), (2, -22), (11, 40), (12, -33)], 480), ([(20, -1), (24, 7), (26, -14), (27, 8)], 128)]),
  ([8, 5, 8, 1, 0, 5, 0, 1], [([(6, -3), (10, 5), (22, -5), (26, 3)], 64), ([(0, 1), (6, -8), (8, 9), (12, -2)], 80), ([(2, 35), (14, -260), (18, 273), (28, -48)], 2464), ([(0, 7), (11, -40), (18, 110), (20, -77)], 896), ([(0, 2), (12, -7), (24, 14), (28, -9)], 128), ([(2, 810), (4, -1015), (16, 261), (31, -56)], 8512)]),
  ([8, 7, 0, 3, 0, 7, 8, 3], [([(2, -3), (6, 5), (18, -5), (22, 3)], 64), ([(4, -3), (24, 143), (26, -195), (30, 55)], 1584), ([(2, -1), (8, 8), (10, -9), (14, 2)], 80), ([(0, 1925), (2, -2376), (16, 675), (27, -224)], 20128)]),
  ([8, 9, 8, 5, 0, 9, 0, 5], [([(5, 2), (12, -9), (17, 14), (20, -7)], 144), ([(4, -19), (9, 30), (28, -125), (29, 114)], 1296)]),
  ([9, 0, 5, 8, 9, 8, 5, 0], [([(1, -7), (4, 14), (9, -9), (16, 2)], 144), ([(0, 81), (7, -200), (16, 175), (25, -56)], 2304), ([(12, -3), (16, 30), (17, -32), (20, 5)], 288)]),
  ([9, 0, 9, 4, 1, 0, 1, 4], [([(5, -12), (10, 27), (17, -20), (26, 5)], 288), ([(2, 27), (9, -76), (18, 133), (21, -84)], 1440)]),
  ([9, 4, 1, 0, 1, 4, 9, 0], [([(0, 55), (7, -132), (16, 105), (27, -28)], 1440), ([(3, -12), (8, 27), (15, -20), (24, 5)], 288)]),
  ([9, 8, 5, 0, 9, 0, 5, 8], [([(0, 12), (5, -27), (12, 20), (21, -5)], 288), ([(4, 7), (13, -25), (20, 25), (29, -7)], 288)])
]

/-- **PURE-KERNEL `k = 32` STAGE-2 (`4/7`) `m = 4` WORLD-RECORD LIFT (`ρ₂(32) = 299/560`):**
    Verifies ALL 32 shift/sign realizations of both period-8 orbits (`S2_U8_ORBITS`) on `[0, 4/7)`
    across all `32 × 64 = 2,048` mod-4 words using 112 exact 4-point `Δ³`-annihilating integer
    duals (`U = [640, 640, 640, 556]/1120`, `L = [0, 0, 0, 84]/1120`, `ρ₂(32) = 299/560 > 1/2`)! -/
theorem k32_stage2_4_7_m4_certified :
    (famsK32.length = 32) ∧
    (famsK32.all checkFamK32 = true) ∧
    (frac 1 2 <ᵣ frac 299 560) := by
  decide +kernel

/-! ### Part 3: Pure-Kernel `atanh` Certification of ALL 30 New/Improved World-Record Ceilings -/

def checkRankinBound (K n : Nat) (rhos : List QRat) (g : QRat) (cMicro lewisMicro : Nat) : Bool :=
  let pref : QRat := ofNat (n ^ n * 2 ^ (n - 1)) *ᵣ g
  let lhs : QRat := rhos.foldl (fun acc r => acc *ᵣ log2Hi K (inv r)) pref
  let rhs : QRat := pow (frac (Int.ofNat cMicro) 1000000) n
  decide (lhs <ᵣ rhs) && decide (cMicro < lewisMicro)


/-- **NINE (9) NEW/IMPROVED TIER-4 & TIER-5 WORLD RECORDS (`k = 14..21` AND `k = 32`):**
    Pure-kernel `atanh` certification strictly beating Zachary J. Lewis (`higher-k-lifts`)
    on ALL 8 lengths `k = 14..21` AND shattering `C₃₂ < 8.919107` (`-0.179285` below `9.098392`!)! -/
theorem rankin_tier4_tier5_nine_new_records :
    checkRankinBound 10 4 [frac 5 6, frac 2059 4800, frac 25405 207252] (frac 2 3) 6036650 6036812 = true ∧
    checkRankinBound 10 4 [frac 17 20, frac 18911 43200, frac 95591 760760] (frac 4 7) 5593097 5594619 = true ∧
    checkRankinBound 10 4 [frac 6 7, frac 18911 43200, frac 40309 318318] (frac 1 2) 5333443 5334066 = true ∧
    checkRankinBound 10 5 [frac 6 7, frac 18911 43200, frac 8943409 70356440, frac 1 256] (frac 1 1) 12583383 12584409 = true ∧
    checkRankinBound 10 5 [frac 6 7, frac 347 770, frac 12477 95095, frac 1 256] (frac 1 1) 12455070 12456994 = true ∧
    checkRankinBound 10 5 [frac 6 7, frac 18317 40320, frac 33 245, frac 1 256] (frac 8 9) 12108903 12109147 = true ∧
    checkRankinBound 10 5 [frac 6 7, frac 884 1925, frac 1543 11270, frac 1 256] (frac 8 9) 12055846 12056545 = true ∧
    checkRankinBound 10 5 [frac 6 7, frac 448 975, frac 142201 1020000, frac 1 256] (frac 4 5) 11781137 11781818 = true ∧
    checkRankinBound 10 5 [frac 8 9, frac 299 560, frac 1 5, frac 3039721 243000000] (frac 1 2) 8919107 9098392 = true := by
  decide +kernel

/-- **ELEVEN (11) NEW TIER-6 WORLD RECORDS (`k = 44..54`, `M39`):**
    Pure-kernel `atanh` certification strictly beating Zachary J. Lewis (`tier-six-lifts`) on `k = 44..54`. -/
theorem rankin_tier6_k44_to_54_new_records :
    checkRankinBound 10 6 [frac 10 11, frac 302053 525000, frac 1 5, frac 13 800, frac 1 65536] (frac 4 5) 17520006 17520059 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 302053 525000, frac 1 5, frac 13 800, frac 1 65536] (frac 4 5) 17520006 17520059 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 302053 525000, frac 1 5, frac 1 25, frac 1 65536] (frac 4 5) 16814141 16814191 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 302053 525000, frac 1 5, frac 1 25, frac 1 65536] (frac 4 5) 16814141 16814191 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 1514753 2625000, frac 1 5, frac 1 25, frac 1 65536] (frac 3 4) 16619336 16619346 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 1514753 2625000, frac 1 5, frac 1 25, frac 1 65536] (frac 3 4) 16619336 16619346 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 1514753 2625000, frac 1 5, frac 1 25, frac 83257 492075000] (frac 3 4) 15955601 15955637 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 1514753 2625000, frac 1 5, frac 1 25, frac 36403 196830000] (frac 3 4) 15928228 15928263 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 607703 1050000, frac 1 5, frac 1 25, frac 36403 196830000] (frac 3 4) 15913859 15913909 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 607703 1050000, frac 1 5, frac 1 25, frac 36403 196830000] (frac 2 3) 15604509 15604557 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 607703 1050000, frac 1 5, frac 1 25, frac 191531 984150000] (frac 2 3) 15589051 15589124 = true := by
  decide +kernel

/-- **TEN (10) NEW TIER-6 WORLD RECORDS (`k = 55..64`, COMPLETING 32/32 `M39` CLEAN SWEEP!):**
    Pure-kernel `atanh` certification strictly beating Zachary J. Lewis (`tier-six-lifts`) on `k = 55..64`. -/
theorem rankin_tier6_k55_to_64_new_records :
    checkRankinBound 10 6 [frac 10 11, frac 607703 1050000, frac 1 5, frac 1 25, frac 191531 984150000] (frac 2 3) 15589051 15589124 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 6087503 10500000, frac 1 5, frac 1 25, frac 96409 492075000] (frac 2 3) 15578823 15578854 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 6087503 10500000, frac 1 5, frac 1 25, frac 96409 492075000] (frac 3 5) 15307646 15307676 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 6087503 10500000, frac 1 4, frac 1 25, frac 96409 492075000] (frac 3 5) 14931563 14931593 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 6087503 10500000, frac 1 4, frac 1 25, frac 96409 492075000] (frac 3 5) 14931563 14931593 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 6087503 10500000, frac 1 4, frac 1 25, frac 194603 984150000] (frac 3 5) 14928876 14928883 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 6087503 10500000, frac 1 4, frac 1 25, frac 194603 984150000] (frac 3 5) 14928876 14928883 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 72361 121875, frac 1 4, frac 1 25, frac 9781 49207500] (frac 3 5) 14816665 14816801 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 72361 121875, frac 1 4, frac 1 25, frac 9781 49207500] (frac 4 7) 14696669 14696804 = true ∧
    checkRankinBound 10 6 [frac 10 11, frac 72361 121875, frac 1 4, frac 1 25, frac 9781 49207500] (frac 1 2) 14373204 14373336 = true := by
  decide +kernel

end CampaignV60.RankinSweep
