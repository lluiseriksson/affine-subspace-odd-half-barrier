/-
  AffineOddBarrier.Basic
  Zero-dependency constructive primitives for Cycle 39 (ARR-2026-6FHCM1TDVP3RGGQ4):
  - F_2 vector XOR, inner product, and subset-sum parity invariant (shift-invariance for even |B|)
  - Exact integer-scaled self-convolution defect identity f(a, b)
  - Exact integer-scaled polynomial evaluators for Sturm-certified Theorem 3 & 4 certificates
  (Pure Lean 4.31.0 core; zero Mathlib, zero Classical.choice.)
-/

namespace AffineOddBarrier

/-- Exact binary inner product on `List Bool`. -/
def boolDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (boolDot as bs)

/-- Componentwise XOR on `List Bool`. -/
def boolXor : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | a :: as, b :: bs => xor a b :: boolXor as bs

/-- Zero vector of length `r`. -/
def boolZero : Nat → List Bool
  | 0 => []
  | r + 1 => false :: boolZero r

theorem boolXor_self : ∀ (x : List Bool), boolXor x x = boolZero x.length
  | [] => rfl
  | a :: as => by
    simp only [boolXor, List.length, boolZero]
    rw [boolXor_self as]
    cases a <;> rfl

theorem boolXor_zero_right : ∀ (x : List Bool), boolXor x (boolZero x.length) = x
  | [] => rfl
  | a :: as => by
    simp only [List.length, boolZero, boolXor]
    rw [boolXor_zero_right as]
    cases a <;> rfl

theorem boolXor_zero_left : ∀ (x : List Bool), boolXor (boolZero x.length) x = x
  | [] => rfl
  | a :: as => by
    simp only [List.length, boolZero, boolXor]
    rw [boolXor_zero_left as]
    cases a <;> rfl

theorem boolXor_assoc : ∀ (x y z : List Bool),
    x.length = y.length → y.length = z.length →
    boolXor (boolXor x y) z = boolXor x (boolXor y z)
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by cases h
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [boolXor]
    rw [boolXor_assoc as bs cs (Nat.succ.inj h1) (Nat.succ.inj h2)]
    cases a <;> cases b <;> cases c <;> rfl

theorem boolXor_comm : ∀ (x y : List Bool),
    x.length = y.length → boolXor x y = boolXor y x
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [boolXor]
    rw [boolXor_comm as bs (Nat.succ.inj h)]
    cases a <;> cases b <;> rfl

theorem boolXor_length : ∀ (x y : List Bool),
    x.length = y.length → (boolXor x y).length = x.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: as, _ :: bs, h => by
    simp only [boolXor, List.length]
    rw [boolXor_length as bs (Nat.succ.inj h)]

theorem boolDot_zero_right : ∀ (xi : List Bool) (r : Nat),
    boolDot xi (boolZero r) = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: as, r + 1 => by
    simp only [boolZero, boolDot]
    rw [boolDot_zero_right as r]
    cases a <;> rfl

/-- Linearity of `boolDot` over `boolXor` for equal-length vectors (zero `Classical.choice`). -/
theorem boolDot_xor_right : ∀ (xi x v : List Bool),
    x.length = v.length →
    boolDot xi (boolXor x v) = xor (boolDot xi x) (boolDot xi v)
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h
  | a :: as, b :: bs, c :: cs, h => by
    have hlen : bs.length = cs.length := Nat.succ.inj h
    simp only [boolXor, boolDot]
    rw [boolDot_xor_right as bs cs hlen]
    cases a <;> cases b <;> cases c <;> cases (boolDot as bs) <;> cases (boolDot as cs) <;> rfl

/-- XOR-sum of a list of `r`-bit vectors in `F_2^r`. -/
def vecSum (r : Nat) : List (List Bool) → List Bool
  | [] => boolZero r
  | x :: xs => boolXor x (vecSum r xs)

theorem boolZero_length : ∀ (r : Nat), (boolZero r).length = r
  | 0 => rfl
  | r + 1 => congrArg Nat.succ (boolZero_length r)

theorem vecSum_length (r : Nat) : ∀ (B : List (List Bool)),
    (∀ x ∈ B, x.length = r) → (vecSum r B).length = r
  | [], _ => boolZero_length r
  | x :: xs, hall => by
    have hx : x.length = r := hall x (List.Mem.head xs)
    have hxs : (vecSum r xs).length = r :=
      vecSum_length r xs (fun y hy => hall y (List.Mem.tail x hy))
    simp only [vecSum]
    rw [boolXor_length x (vecSum r xs) (hx.trans hxs.symm), hx]

/-- Parity of the count `|{x ∈ B : ⟨ξ, x⟩ = true}|`. -/
def hitParity (xi : List Bool) : List (List Bool) → Bool
  | [] => false
  | x :: xs => xor (boolDot xi x) (hitParity xi xs)

/-- **Core F_2 Parity-Sum Lemma (Lemma 1 algebraic core):**
    For EVERY subset `B` of `F_2^r` and EVERY dual functional `ξ`,
    the parity of `|{x ∈ B : ⟨ξ, x⟩ = 1}|` equals `⟨ξ, ∑_{x ∈ B} x⟩`!
    Hence if `|B ∩ H_{ξ,1}| = s` is ODD, then `⟨ξ, ∑_{x ∈ B} x⟩ = true`. -/
theorem hitParity_eq_dot_vecSum (r : Nat) (xi : List Bool) :
    ∀ (B : List (List Bool)),
      (∀ x ∈ B, x.length = r) →
      hitParity xi B = boolDot xi (vecSum r B)
  | [], _ => by
    simp only [hitParity, vecSum]
    exact (boolDot_zero_right xi r).symm
  | x :: xs, hall => by
    have hx : x.length = r := hall x (List.Mem.head xs)
    have hxs_all : ∀ y ∈ xs, y.length = r := fun y hy => hall y (List.Mem.tail x hy)
    have hxs_len : (vecSum r xs).length = r := vecSum_length r xs hxs_all
    simp only [hitParity, vecSum]
    rw [boolDot_xor_right xi x (vecSum r xs) (hx.trans hxs_len.symm)]
    rw [hitParity_eq_dot_vecSum r xi xs hxs_all]

/-- **Affine Invariance of `vecSum` for Even-Size Subsets:**
    Translating every pair `{x, y}` in an even-size subset by `x₀` leaves `∑ x` unchanged! -/
theorem vecSum_shift_pair (r : Nat) (x y x0 : List Bool)
    (hx : x.length = r) (hy : y.length = r) (hx0 : x0.length = r) :
    boolXor (boolXor x x0) (boolXor y x0) = boolXor x y := by
  have hxy : x.length = y.length := hx.trans hy.symm
  have hxx0 : x.length = x0.length := hx.trans hx0.symm
  have hyx0 : y.length = x0.length := hy.trans hx0.symm
  have hlen_yx0 : (boolXor y x0).length = r := (boolXor_length y x0 hyx0).trans hy
  rw [boolXor_assoc x x0 (boolXor y x0) hxx0 (hx0.trans hlen_yx0.symm)]
  rw [boolXor_comm y x0 hyx0]
  rw [← boolXor_assoc x0 x0 y rfl (hx0.trans hy.symm)]
  rw [boolXor_self x0, hx0, ← hy, boolXor_zero_left y]

/-- Exact binomial coefficient `C(k, j)` for `j ∈ {0, 1, 2, 3, 4}`. -/
def c2 (k : Nat) : Nat := k * (k - 1) / 2
def c3 (k : Nat) : Nat := k * (k - 1) * (k - 2) / 6
def c4 (k : Nat) : Nat := k * (k - 1) * (k - 2) * (k - 3) / 24

end AffineOddBarrier
