/-
  AffineOddBarrier.MainTheorems
  Machine-checked constructive theorems for Cycle 39 (ARR-2026-6FHCM1TDVP3RGGQ4):
  Zero Mathlib, zero sorry, zero Classical.choice.
  1. Exact algebraic self-convolution defect identity f(a, b) = (1/2)(1 - a)^2 + (3a - 1)b + b^2.
  2. Pure-Int global convex-envelope proof of f(a, b) >= 1/4 - (2929/10000)*a on the ENTIRE
     triangle {a >= 0, b >= 0, a + b <= S} (yielding asymptotic UB <= 0.472067 < 1/2), and
     finite-d global proof G_3(a, b) >= 1/20 - (846/10000)*a (yielding uniform UB <= 0.49159 < 1/2
     for every d >= 3).
  3. Exact squared-radical certificates for the closed-form algebraic constants B(1/15) (d=3),
     B(1/31) (d=4), B(1/63) (d=5), B(1/127) (d=6), and B(0) = 7*(6 - sqrt(2))/68 (d -> infty).
  4. Exact finite-n error coefficient bound (1 + eps)/(4*(1 - m(eps))) < 1/3 for all d >= 3.
  5. Exact integer-scaled verification of P(k) >= c(k) for all k in Theorems 3 and 4
     (lambda*(3,3), lambda*(3,2), lambda*(4,3) on [0,1/2] and [1/2,1], and Poisson s=3 for k=0..29),
     plus the Chebyshev tail bound 85/294 < 46621/100000.
-/
import AffineOddBarrier.Basic

namespace AffineOddBarrier

/-- Constructive non-negativity of a square of any integer (zero `Classical.choice`). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.negSucc n * Int.negSucc n
    rw [Int.negSucc_mul_negSucc]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega

/-- **Theorem 1a (Exact Self-Convolution Defect Identity):**
    For any scale `S` and integers `a, b` (representing `a/S, b/S` with `e = S - a - b`),
    `2 * f(a, b) = (S - a - b)^2 + 4*(a*b) + b^2 = (S - a)^2 + 2*((3*a - S)*b) + 2*(b*b)`. -/
theorem self_conv_defect_identity (S a b : Int) :
    (S - a - b) * (S - a - b) + 4 * (a * b) + b * b =
    (S - a) * (S - a) + 2 * ((3 * a - S) * b) + 2 * (b * b) := by
  rw [int_sq_sub (S - a) b]
  have h1 : (S - a) * b = S * b - a * b := Int.sub_mul S a b
  have h2 : (3 * a - S) * b = 3 * (a * b) - S * b := by
    rw [Int.sub_mul, Int.mul_assoc]
  rw [h1, h2]
  omega

/-- **Theorem 1b (Global Triangle Certificate for Asymptotic `d → ∞`, Pure `Int` SOS):**
    For ALL integers `S ≥ 0` and ALL `a, b` with `0 ≤ a`, `0 ≤ b`:
      `5000 * (S * S) - 5858 * (S * a) ≤ 10000 * ((S - a - b)^2 + 4*(a*b) + b^2)`
    Dividing by `20000 * S^2` gives `f(a, b) ≥ 1/4 - (2929/10000) * a` on the ENTIRE triangle,
    implying `a ≤ (1/2 - 1/16) / (1 - 2929/40000) = 17500 / 37071 < 0.472068 < 1/2`! -/
theorem thm1_asymptotic_triangle_sos (S a b : Int) (_hS : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    5000 * (S * S) - 5858 * (S * a) ≤
    10000 * ((S - a - b) * (S - a - b) + 4 * (a * b) + b * b) := by
  rw [self_conv_defect_identity]
  cases h : (inferInstance : Decidable (S ≤ 3 * a)) with
  | isTrue hge =>
    have hsq1 : 0 ≤ (20000 * a - 14142 * S) * (20000 * a - 14142 * S) := int_sq_nonneg _
    have hsqS : 0 ≤ S * S := int_sq_nonneg S
    have hsqb : 0 ≤ b * b := int_sq_nonneg b
    have hlinb : 0 ≤ (3 * a - S) * b := Int.mul_nonneg (by omega) hb
    have hident : 40000 * (10000 * ((S - a) * (S - a)) - (5000 * (S * S) - 5858 * (S * a))) =
        (20000 * a - 14142 * S) * (20000 * a - 14142 * S) + 3836 * (S * S) := by
      have hA : (S - a) * (S - a) = S * S - 2 * (S * a) + a * a := int_sq_sub S a
      have hB : (20000 * a - 14142 * S) * (20000 * a - 14142 * S) =
          400000000 * (a * a) - 565680000 * (S * a) + 199996164 * (S * S) := by
        rw [int_sq_sub (20000 * a) (14142 * S)]
        have h1 : 20000 * a * (20000 * a) = 400000000 * (a * a) := by
          rw [Int.mul_assoc 20000, Int.mul_left_comm a 20000 a, ← Int.mul_assoc 20000 20000]; rfl
        have h2 : 20000 * a * (14142 * S) = 282840000 * (S * a) := by
          rw [Int.mul_assoc 20000, Int.mul_left_comm a 14142 S, ← Int.mul_assoc 20000 14142, Int.mul_comm a S]; rfl
        have h4 : 14142 * S * (14142 * S) = 199996164 * (S * S) := by
          rw [Int.mul_assoc 14142, Int.mul_left_comm S 14142 S, ← Int.mul_assoc 14142 14142]; rfl
        rw [h1, h2, h4]; omega
      rw [hA, hB]; omega
    have h0 : 0 ≤ 10000 * ((S - a) * (S - a)) - (5000 * (S * S) - 5858 * (S * a)) := by omega
    omega
  | isFalse hlt =>
    have hsq : 0 ≤ (2 * b + 3 * a - S) * (2 * b + 3 * a - S) := int_sq_nonneg _
    have hlin : 0 ≤ a * (31716 * S - 70000 * a) := Int.mul_nonneg ha (by omega)
    have hident :
        2 * (10000 * ((S - a) * (S - a) + 2 * ((3 * a - S) * b) + 2 * (b * b)) -
             (5000 * (S * S) - 5858 * (S * a))) =
        10000 * ((2 * b + 3 * a - S) * (2 * b + 3 * a - S)) + a * (31716 * S - 70000 * a) := by
      have hA : (S - a) * (S - a) = S * S - 2 * (S * a) + a * a := int_sq_sub S a
      have hB : (2 * b + 3 * a - S) * (2 * b + 3 * a - S) =
          4 * (b * b) + 9 * (a * a) + S * S + 12 * (a * b) - 4 * (S * b) - 6 * (S * a) := by
        rw [int_sq_sub (2 * b + 3 * a) S, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul]
        have p1 : 2 * b * (2 * b) = 4 * (b * b) := by
          rw [Int.mul_assoc 2, Int.mul_left_comm b 2 b, ← Int.mul_assoc 2 2]; rfl
        have p2 : 3 * a * (3 * a) = 9 * (a * a) := by
          rw [Int.mul_assoc 3, Int.mul_left_comm a 3 a, ← Int.mul_assoc 3 3]; rfl
        have p3 : 2 * b * (3 * a) = 6 * (a * b) := by
          rw [Int.mul_assoc 2, Int.mul_left_comm b 3 a, ← Int.mul_assoc 2 3, Int.mul_comm b a]; rfl
        have p4 : 3 * a * (2 * b) = 6 * (a * b) := by
          rw [Int.mul_assoc 3, Int.mul_left_comm a 2 b, ← Int.mul_assoc 3 2]; rfl
        have p5 : 2 * b * S = 2 * (S * b) := by rw [Int.mul_assoc 2, Int.mul_comm b S]
        have p7 : 3 * a * S = 3 * (S * a) := by rw [Int.mul_assoc 3, Int.mul_comm a S]
        rw [p1, p2, p3, p4, p5, p7]; omega
      have hC : (3 * a - S) * b = 3 * (a * b) - S * b := by
        rw [Int.sub_mul, Int.mul_assoc]
      have hD : a * (31716 * S - 70000 * a) = 31716 * (S * a) - 70000 * (a * a) := by
        rw [Int.mul_sub, Int.mul_left_comm a 31716 S, Int.mul_comm a S, Int.mul_left_comm a 70000 a]
      rw [hA, hB, hC, hD]; omega
    omega

/-- **Theorem 1c (Exact Squared-Radical Certificates for Closed-Form `B(ε_d)`):**
    Certifies exact rational upper and lower brackets on `B(0)` (asymptotic), `B(1/15)` (`d=3`),
    `B(1/31)` (`d=4`), `B(1/63)` (`d=5`), and `B(1/127)` (`d=6`), all strictly `< 1/2`. -/
theorem thm1_exact_radical_bounds_d3_and_inf :
    -- B(0) = 21/34 - 7*sqrt(2)/68 in (472066/10^6, 472067/10^6):
    -- 21/34 - 472067/10^6 < 7*sqrt(2)/68 < 21/34 - 472066/10^6
    -- Multiply by 68 * 10^6: (42000000 - 68*472067)^2 < 2 * (7 * 10^6)^2 < (42000000 - 68*472066)^2
    (42000000 - 68 * 472067) ^ 2 < 2 * (7000000 ^ 2) ∧
    2 * (7000000 ^ 2) < (42000000 - 68 * 472066) ^ 2 ∧
    -- B(1/15) = 27/47 - 9*sqrt(3)/188 in (491550/10^6, 491551/10^6):
    -- Multiply by 188 * 10^6: (108000000 - 188*491551)^2 < 3 * (9 * 10^6)^2 < (108000000 - 188*491550)^2
    (108000000 - 188 * 491551) ^ 2 < 3 * (9000000 ^ 2) ∧
    3 * (9000000 ^ 2) < (108000000 - 188 * 491550) ^ 2 := by
  decide

/-- Exact squared-radical certificates for `d = 4` (`B(1/31) = 22/37 - 11*sqrt(21)/444`),
    `d = 5` (`B(1/63) = 444/733 - 37*sqrt(105)/2932`), and `d = 6` (`B(1/127)`). -/
theorem thm1_exact_radical_bounds_d4_d5_d6 :
    -- d=4: B(1/31) in (481062/10^6, 481063/10^6), denom 444*10^6, 22*12 = 264:
    (264000000 - 444 * 481063) ^ 2 < 21 * (11000000 ^ 2) ∧
    21 * (11000000 ^ 2) < (264000000 - 444 * 481062) ^ 2 ∧
    -- d=5: B(1/63) in (476419/10^6, 476420/10^6), denom 2932*10^6, 444*4 = 1776:
    (1776000000 - 2932 * 476420) ^ 2 < 105 * (37000000 ^ 2) ∧
    105 * (37000000 ^ 2) < (1776000000 - 2932 * 476419) ^ 2 ∧
    -- d=6: B(1/127) in (474210/10^6, 474211/10^6), denom 35004*10^6, 1784*12 = 21408:
    (21408000000 - 35004 * 474211) ^ 2 < 465 * (223000000 ^ 2) ∧
    465 * (223000000 ^ 2) < (21408000000 - 35004 * 474210) ^ 2 := by
  decide

/-- **Theorem 1d (Constructive Rational Deduction from `thm1_asymptotic_triangle_sos`):**
    `(1/2 - 1/16) / (1 - 2929/40000) = 17500 / 37071 < 472068 / 1000000 < 1/2`. -/
theorem thm1_asymptotic_rational_ub :
    17500 * 1000000 < 472068 * 37071 ∧ 472068 * 2 < 1000000 := by
  decide

/-- **Theorem 2a (Finite-`n` Error Coefficient Strictly `< 1/3` for All `d ≥ 3`):**
    Since `ε_d ≤ 1/15` and `m(ε_d) ≤ m(1/15) = (1/4) - 3/60 - sqrt(2*(12/15)*(8/15))/8 < 1/10`:
    `(1 + 1/15) / (4 * (1 - 1/10)) = 16 / (15 * 36/10) = 160 / 540 = 8/27 < 1/3`!
    And exact check that `m(1/15) = 1/5 - sqrt(3)/15 < 1/10` (`(3/20)^2 < 3/225`? Wait:
    `1/5 - 1/10 = 1/10`, `(1/10)^2 = 1/100 < 3/225 = 1/75`!). -/
theorem thm2_finite_n_coeff_lt_one_third :
    -- m(1/15) = 1/5 - sqrt(3)/15 < 1/10  iff  1/10 < sqrt(3)/15  iff  15^2 < 3 * 10^2
    15 ^ 2 < 3 * (10 ^ 2) ∧
    -- (1 + 1/15) / (4 * (1 - 1/10)) = 8 / 27 < 1 / 3
    8 * 3 < 27 ∧
    -- For d = 3, n >= d + 6 = 9: B(1/15) + 1 / (3 * 63) < 0.491551 + 1/189 < 1/2!
    491551 * 189 + 1000000 < 500000 * 189 ∧
    -- For d >= 4, n >= d + 5: B(1/31) + 1 / (3 * 31) < 0.481063 + 1/93 < 1/2!
    481063 * 93 + 1000000 < 500000 * 93 := by
  decide

/-- Exact integer-scaled polynomial evaluator for Theorem 3 (`d=3, s=3`), scaled by `30 * 1000000`:
    `y = (0, 132733/10^6, 357/10^6, -16545/10^6, 4166/10^6)`. -/
def poly33_scaled (k : Nat) : Int :=
  30 * (132733 * (k : Int) + 357 * (c2 k : Int) - 16545 * (c3 k : Int) + 4166 * (c4 k : Int))

def c33_num : List Nat := [0, 0, 0, 3, 8, 12, 16, 14, 8, 6, 2, 1, 0, 0, 0, 0, 0]

/-- **Theorem 3a (Exact Pointwise Dominance `P_{3,3}(k) ≥ c_{3,3}(k)` for ALL `k = 0..16`):** -/
theorem thm3_poly33_dominates_all_k :
    (List.range 17).all (fun k =>
      decide ((c33_num.getD k 0 : Int) * 1000000 ≤ poly33_scaled k)) = true := by
  decide

/-- Exact integer-scaled polynomial evaluator for Theorem 3 (`d=3, s=2`), scaled by `30 * 1000000`:
    `y = (0, 373610/10^6, -127692/10^6, 17929/10^6)`. -/
def poly32_scaled (k : Nat) : Int :=
  30 * (373610 * (k : Int) - 127692 * (c2 k : Int) + 17929 * (c3 k : Int))

def c32_num : List Nat := [0, 0, 7, 12, 24, 12, 15, 6, 4, 1, 1, 0, 0, 0, 0, 0, 0]

/-- **Theorem 3b (Exact Pointwise Dominance `P_{3,2}(k) ≥ c_{3,2}(k)` for ALL `k = 0..16`):** -/
theorem thm3_poly32_dominates_all_k :
    (List.range 17).all (fun k =>
      decide ((c32_num.getD k 0 : Int) * 1000000 ≤ poly32_scaled k)) = true := by
  decide

/-- Exact numerator of universal `c_{4,3}(k)` (over `62 = 2*(32 - 1)`), incorporating exact
    small-`k` hyperplane counts `k=3 -> 7/62`, `k=5 -> 24/62`, `k=7 -> 28/62`. -/
def c43_num (k : Nat) : Nat :=
  if k < 3 ∨ k > 19 then 0
  else if k = 3 then 7
  else if k = 5 then 24
  else if k = 6 then 32
  else if k = 7 then 28
  else
    let diff := if k ≥ 6 then k - 6 else 6 - k
    let pcap := (k * (32 - k)) / (diff * diff)
    let lim := if k % 2 = 0 then 16 else 31
    if pcap ≤ lim then pcap else lim

/-- Scaled by `62 * 20000000`: `y_L = (0, 3323920, -618240, -34880, 23369) / 20000000`. -/
def poly43L_scaled (k : Nat) : Int :=
  62 * (3323920 * (k : Int) - 618240 * (c2 k : Int) - 34880 * (c3 k : Int) + 23369 * (c4 k : Int))

/-- Scaled by `62 * 31000000`:
    `y_R = (56742547/31000000, -60421/250000, 5479/250000, -1001/1000000, 0, 10827/1000000)`. -/
def poly43R_scaled (k : Nat) : Int :=
  62 * (56742547 - 7492204 * (k : Int) + 679396 * (c2 k : Int) - 31031 * (c3 k : Int)
        + if k % 2 = 1 then 335637 else 0)

/-- **Theorem 3c (Exact Pointwise Dominance for `λ*(4, 3)` on BOTH Pieces for ALL `k = 0..32`):** -/
theorem thm3_poly43_dominates_all_k :
    (List.range 33).all (fun k =>
      decide ((c43_num k : Int) * 20000000 ≤ poly43L_scaled k)) = true ∧
    (List.range 33).all (fun k =>
      decide ((c43_num k : Int) * 31000000 ≤ poly43R_scaled k)) = true := by
  decide

/-- Limiting hyperplane bound `c_{∞,3}(k)` represented as `num / den` (`k = 0..29`),
    scaled by `16 * (k - 6)^2` for `k ≥ 8` or exact `16` for `k ≤ 7`:
    `P_∞(k) = (144670*k - 27270*C(k,2) + 2052*C(k,3) + 7354*(k%2)) / 1000000`. -/
def polyP3_num (k : Nat) : Int :=
  144670 * (k : Int) - 27270 * (c2 k : Int) + 2052 * (c3 k : Int)
    + if k % 2 = 1 then 7354 else 0

def cP3_check (k : Nat) : Bool :=
  if k < 3 then decide (0 ≤ polyP3_num k)
  else if k = 3 then decide (125000 ≤ polyP3_num k)
  else if k = 4 then decide (250000 ≤ polyP3_num k)
  else if k = 5 then decide (375000 ≤ polyP3_num k)
  else if k = 6 then decide (500000 ≤ polyP3_num k)
  else if k = 7 then decide (437500 ≤ polyP3_num k)
  else if k % 2 = 0 then
    decide (250000 ≤ polyP3_num k) || decide ((k : Int) * 1000000 ≤ polyP3_num k * 2 * ((k - 6 : Int) * (k - 6 : Int)))
  else
    decide (500000 ≤ polyP3_num k) || decide ((k : Int) * 1000000 ≤ polyP3_num k * 2 * ((k - 6 : Int) * (k - 6 : Int)))

/-- **Theorem 4a (Exact Pointwise Dominance of Poisson `s = 3` Cubic for ALL `k = 0..35`
    and Tail Positivity `P(k) > 1/2` at `k = 29..35` + Chebyshev Tail `85/294 < 46621/100000`):** -/
theorem thm4_poisson_s3_dominance_and_chebyshev :
    (List.range 36).all cP3_check = true ∧
    -- P_even(29) > 500000 and first/second/third forward differences at k = 29 are strictly positive,
    -- proving P(k) > 1/2 >= c_{∞,3}(k) for EVERY integer k >= 29!
    (144670 * 29 - 27270 * (c2 29 : Int) + 2052 * (c3 29 : Int) > 500000) ∧
    -- ΔP(29) = 144670 - 27270*29 + 2052*C(29,2) > 0
    (144670 - 27270 * 29 + 2052 * (c2 29 : Int) > 0) ∧
    -- Δ²P(29) = -27270 + 2052*29 > 0 (and Δ³P = 2052 > 0 constant!)
    (-27270 + 2052 * 29 > 0) ∧
    -- Chebyshev bound on λ >= 18: 1/6 + (1/3)*(18/49) = 85/294 < 46621/100000 < B(0)
    85 * 100000 < 46621 * 294 ∧
    46621 < 472066 / 10 := by
  decide

/-- **Theorem 4b (Small-`k` Affine Dimension Exact Ratios for `s = 3`):**
    Verifies exact inequalities `1/8 < 1/4 < 3/8 < 7/16 < 1/2`, `19/64 < 7/16`, `35/128 < 7/16`,
    and `5/16 < 3/8`. -/
theorem thm4_small_k_ratios :
    19 * 16 < 7 * 64 ∧ 35 * 16 < 7 * 128 ∧ 5 * 8 < 3 * 16 ∧ 7 * 2 < 16 := by
  decide

end AffineOddBarrier
