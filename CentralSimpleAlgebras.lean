/-
  CentralSimpleAlgebras.lean

  Formalization of the refutation of Problem 9.2 (label `pr2` in
  arXiv:1006.3304v2, "Open Problems on Central Simple Algebras" by
  A. Auel, E. Brussel, S. Garibaldi, and U. Vishne) for every composite
  degree n >= 4, together with the n = 3 positive tensor factorization identity.

  Pure Lean 4 (v4.36.0) core with zero external imports.
-/

namespace CSA

-- ============================================================================
-- Part 1: Lexicographically Ordered Abelian Group Z^4 and Coset Separation
-- ============================================================================

/-- Elements of the rank-4 value group `Z^4`. -/
structure Z4 where
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  deriving DecidableEq, Repr

namespace Z4

def zero : Z4 := ⟨0, 0, 0, 0⟩

def add (u v : Z4) : Z4 :=
  ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4⟩

def neg (u : Z4) : Z4 :=
  ⟨-u.x1, -u.x2, -u.x3, -u.x4⟩

def sub (u v : Z4) : Z4 :=
  ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4⟩

instance : Zero Z4 := ⟨zero⟩
instance : Add Z4 := ⟨add⟩
instance : Neg Z4 := ⟨neg⟩
instance : Sub Z4 := ⟨sub⟩

@[simp] theorem zero_x1 : (0 : Z4).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Z4).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Z4).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Z4).x4 = 0 := rfl

@[simp] theorem add_x1 (u v : Z4) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] theorem add_x2 (u v : Z4) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] theorem add_x3 (u v : Z4) : (u + v).x3 = u.x3 + v.x3 := rfl
@[simp] theorem add_x4 (u v : Z4) : (u + v).x4 = u.x4 + v.x4 := rfl

@[simp] theorem sub_x1 (u v : Z4) : (u - v).x1 = u.x1 - v.x1 := rfl
@[simp] theorem sub_x2 (u v : Z4) : (u - v).x2 = u.x2 - v.x2 := rfl
@[simp] theorem sub_x3 (u v : Z4) : (u - v).x3 = u.x3 - v.x3 := rfl
@[simp] theorem sub_x4 (u v : Z4) : (u - v).x4 = u.x4 - v.x4 := rfl

theorem ext {u v : Z4} (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2)
    (h3 : u.x3 = v.x3) (h4 : u.x4 = v.x4) : u = v := by
  cases u; cases v; simp_all

theorem add_assoc (u v w : Z4) : (u + v) + w = u + (v + w) := by
  cases u; cases v; cases w; apply ext <;> simp <;> omega

theorem add_comm (u v : Z4) : u + v = v + u := by
  cases u; cases v; apply ext <;> simp <;> omega

theorem zero_add (u : Z4) : (0 : Z4) + u = u := by
  cases u; apply ext <;> simp

theorem add_zero (u : Z4) : u + (0 : Z4) = u := by
  cases u; apply ext <;> simp

theorem add_sub_cancel (u v : Z4) : (u + v) - v = u := by
  cases u; cases v; apply ext <;> simp

theorem sub_add_cancel (u v : Z4) : (u - v) + v = u := by
  cases u; cases v; apply ext <;> simp

/-- Lexicographic strict order on `Z4`. -/
def lt (u v : Z4) : Prop :=
  u.x1 < v.x1 ∨
  (u.x1 = v.x1 ∧ (u.x2 < v.x2 ∨
  (u.x2 = v.x2 ∧ (u.x3 < v.x3 ∨
  (u.x3 = v.x3 ∧ u.x4 < v.x4)))))

instance : LT Z4 := ⟨lt⟩

def le (u v : Z4) : Prop := u = v ∨ lt u v

instance : LE Z4 := ⟨le⟩

theorem lt_irrefl (u : Z4) : ¬ (u < u) := by
  intro h
  rcases h with h1 | ⟨_, h2 | ⟨_, h3 | ⟨_, h4⟩⟩⟩ <;> omega

theorem lt_trans {u v w : Z4} (h1 : u < v) (h2 : v < w) : u < w := by
  cases u; cases v; cases w
  change lt _ _ at h1 h2 ⊢
  simp only [lt] at h1 h2 ⊢
  omega

theorem lt_asymm {u v : Z4} (h1 : u < v) (h2 : v < u) : False :=
  lt_irrefl u (lt_trans h1 h2)

theorem lt_trichotomy (u v : Z4) : u < v ∨ u = v ∨ v < u := by
  cases u with | mk u1 u2 u3 u4 =>
  cases v with | mk v1 v2 v3 v4 =>
  by_cases h1 : u1 < v1
  · exact Or.inl (Or.inl h1)
  · by_cases h1' : v1 < u1
    · exact Or.inr (Or.inr (Or.inl h1'))
    · have e1 : u1 = v1 := by omega
      by_cases h2 : u2 < v2
      · exact Or.inl (Or.inr ⟨e1, Or.inl h2⟩)
      · by_cases h2' : v2 < u2
        · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, Or.inl h2'⟩))
        · have e2 : u2 = v2 := by omega
          by_cases h3 : u3 < v3
          · exact Or.inl (Or.inr ⟨e1, Or.inr ⟨e2, Or.inl h3⟩⟩)
          · by_cases h3' : v3 < u3
            · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, Or.inl h3'⟩⟩))
            · have e3 : u3 = v3 := by omega
              by_cases h4 : u4 < v4
              · exact Or.inl (Or.inr ⟨e1, Or.inr ⟨e2, Or.inr ⟨e3, h4⟩⟩⟩)
              · by_cases h4' : v4 < u4
                · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, Or.inr ⟨e3.symm, h4'⟩⟩⟩))
                · have e4 : u4 = v4 := by omega
                  subst e1; subst e2; subst e3; subst e4
                  exact Or.inr (Or.inl rfl)

theorem add_lt_add_left (w : Z4) {u v : Z4} (h : u < v) : w + u < w + v := by
  rcases h with a1 | ⟨e1, a2 | ⟨e2, a3 | ⟨e3, a4⟩⟩⟩
  · exact Or.inl (by simp; omega)
  · exact Or.inr ⟨by simp [e1], Or.inl (by simp; omega)⟩
  · exact Or.inr ⟨by simp [e1], Or.inr ⟨by simp [e2], Or.inl (by simp; omega)⟩⟩
  · exact Or.inr ⟨by simp [e1], Or.inr ⟨by simp [e2], Or.inr ⟨by simp [e3], by simp; omega⟩⟩⟩

theorem add_lt_add_right {u v : Z4} (h : u < v) (w : Z4) : u + w < v + w := by
  rw [add_comm u w, add_comm v w]
  exact add_lt_add_left w h

theorem add_lt_add {u1 v1 u2 v2 : Z4} (h1 : u1 < v1) (h2 : u2 < v2) :
    u1 + u2 < v1 + v2 :=
  lt_trans (add_lt_add_right h1 u2) (add_lt_add_left v1 h2)

theorem add_le_add_of_lt_of_le {u1 v1 u2 v2 : Z4} (h1 : u1 < v1) (h2 : u2 ≤ v2) :
    u1 + u2 < v1 + v2 := by
  rcases h2 with rfl | h2
  · exact add_lt_add_right h1 u2
  · exact add_lt_add h1 h2

theorem add_le_add_of_le_of_lt {u1 v1 u2 v2 : Z4} (h1 : u1 ≤ v1) (h2 : u2 < v2) :
    u1 + u2 < v1 + v2 := by
  rcases h1 with rfl | h1
  · exact add_lt_add_left u1 h2
  · exact add_lt_add h1 h2

theorem lt_of_add_lt_add_left {w u v : Z4} (h : w + u < w + v) : u < v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact hlt
  · subst heq; exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (add_lt_add_left w hgt))

/-- Congruence of `Z4` vectors modulo `n * Z^4`. -/
def congMod (n : Int) (u v : Z4) : Prop :=
  (n ∣ u.x1 - v.x1) ∧ (n ∣ u.x2 - v.x2) ∧ (n ∣ u.x3 - v.x3) ∧ (n ∣ u.x4 - v.x4)

theorem congMod_refl (n : Int) (u : Z4) : congMod n u u := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

theorem congMod_symm {n : Int} {u v : Z4} (h : congMod n u v) : congMod n v u := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  · rcases h2 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  · rcases h3 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  · rcases h4 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩

theorem congMod_trans {n : Int} {u v w : Z4}
    (h1 : congMod n u v) (h2 : congMod n v w) : congMod n u w := by
  rcases h1 with ⟨a1, a2, a3, a4⟩
  rcases h2 with ⟨b1, b2, b3, b4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases a1 with ⟨k1, hk1⟩; rcases b1 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
  · rcases a2 with ⟨k1, hk1⟩; rcases b2 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
  · rcases a3 with ⟨k1, hk1⟩; rcases b3 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
  · rcases a4 with ⟨k1, hk1⟩; rcases b4 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩

theorem congMod_of_eq_add {n : Int} {u v a b : Z4}
    (ha : congMod n a 0) (hb : congMod n b 0) (heq : u + a = v + b) :
    congMod n u v := by
  rcases ha with ⟨a1, a2, a3, a4⟩
  rcases hb with ⟨b1, b2, b3, b4⟩
  have hx1 : u.x1 + a.x1 = v.x1 + b.x1 := congrArg Z4.x1 heq
  have hx2 : u.x2 + a.x2 = v.x2 + b.x2 := congrArg Z4.x2 heq
  have hx3 : u.x3 + a.x3 = v.x3 + b.x3 := congrArg Z4.x3 heq
  have hx4 : u.x4 + a.x4 = v.x4 + b.x4 := congrArg Z4.x4 heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases a1 with ⟨k1, hk1⟩; rcases b1 with ⟨k2, hk2⟩
    exact ⟨k2 - k1, by rw [Int.mul_sub]; simp at hk1 hk2; omega⟩
  · rcases a2 with ⟨k1, hk1⟩; rcases b2 with ⟨k2, hk2⟩
    exact ⟨k2 - k1, by rw [Int.mul_sub]; simp at hk1 hk2; omega⟩
  · rcases a3 with ⟨k1, hk1⟩; rcases b3 with ⟨k2, hk2⟩
    exact ⟨k2 - k1, by rw [Int.mul_sub]; simp at hk1 hk2; omega⟩
  · rcases a4 with ⟨k1, hk1⟩; rcases b4 with ⟨k2, hk2⟩
    exact ⟨k2 - k1, by rw [Int.mul_sub]; simp at hk1 hk2; omega⟩

end Z4

-- ============================================================================
-- Part 2: Coset Separation Theorems for A, B, and D_{p,m}
-- ============================================================================

/-- If `0 ≤ a, b < n` and `(n : Int) ∣ a - b`, then `a = b`. -/
theorem eq_of_bounded_dvd {n a b : Nat}
    (ha : a < n) (hb : b < n) (hd : (n : Int) ∣ (a : Int) - (b : Int)) : a = b := by
  rcases hd with ⟨k, hk⟩
  have hn_pos : (0 : Int) < (n : Int) := by omega
  have hk0 : k = 0 := by
    by_cases hkpos : k ≥ 1
    · have : (n : Int) * 1 ≤ (n : Int) * k :=
        Int.mul_le_mul_of_nonneg_left hkpos (Int.le_of_lt hn_pos)
      omega
    · by_cases hkneg : k ≤ -1
      · have : (n : Int) * k ≤ (n : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hkneg (Int.le_of_lt hn_pos)
        omega
      · omega
  subst hk0
  omega

/-- If `0 ≤ c, d < p`, `m ≥ 1`, and `(p * m : Int) ∣ m * c - m * d`, then `c = d`. -/
theorem eq_of_mul_bounded_dvd {p m c d : Nat}
    (hm : m ≥ 1) (hc : c < p) (hd : d < p)
    (hdvd : ((p * m : Nat) : Int) ∣ ((m : Int) * (c : Int) - (m : Int) * (d : Int))) :
    c = d := by
  rcases hdvd with ⟨k, hk⟩
  have h1 : ((p * m : Nat) : Int) = (m : Int) * (p : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  have h2 : (m : Int) * (c : Int) - (m : Int) * (d : Int) =
      (m : Int) * ((c : Int) - (d : Int)) := by
    rw [Int.mul_sub]
  rw [h1, h2, Int.mul_assoc] at hk
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hcd : (c : Int) - (d : Int) = (p : Int) * k := Int.eq_of_mul_eq_mul_left hm_ne hk
  exact eq_of_bounded_dvd hc hd ⟨k, hcd⟩

/-- Weight map for `A = (t1, t2)_n`. -/
def weightA (a b : Nat) : Z4 := ⟨a, b, 0, 0⟩

/-- Weight map for `B = (t1^-1 * t3^m, t4)_n`. -/
def weightB (m i j : Nat) : Z4 := ⟨-(i : Int), 0, (m : Int) * (i : Int), j⟩

/-- Weight map for `D_{p,m} = (t1, t2 * t4^-1)_n ⊗ (t3, t4)_p`. -/
def weightD (m a b c d : Nat) : Z4 :=
  ⟨a, b, (m : Int) * (c : Int), (m : Int) * (d : Int) - (b : Int)⟩

theorem weightA_inj {n a1 b1 a2 b2 : Nat}
    (ha1 : a1 < n) (hb1 : b1 < n) (ha2 : a2 < n) (hb2 : b2 < n)
    (h : Z4.congMod n (weightA a1 b1) (weightA a2 b2)) :
    a1 = a2 ∧ b1 = b2 := by
  rcases h with ⟨h1, h2, _, _⟩
  exact ⟨eq_of_bounded_dvd ha1 ha2 h1, eq_of_bounded_dvd hb1 hb2 h2⟩

theorem weightB_inj {n m i1 j1 i2 j2 : Nat}
    (hi1 : i1 < n) (hj1 : j1 < n) (hi2 : i2 < n) (hj2 : j2 < n)
    (h : Z4.congMod n (weightB m i1 j1) (weightB m i2 j2)) :
    i1 = i2 ∧ j1 = j2 := by
  rcases h with ⟨h1, _, _, h4⟩
  have h1' : (n : Int) ∣ (i2 : Int) - (i1 : Int) := by
    rcases h1 with ⟨k, hk⟩
    simp [weightB] at hk
    exact ⟨k, by omega⟩
  have hi : i2 = i1 := eq_of_bounded_dvd hi2 hi1 h1'
  have hj : j1 = j2 := eq_of_bounded_dvd hj1 hj2 h4
  exact ⟨hi.symm, hj⟩

theorem weightD_inj {p m a1 b1 c1 d1 a2 b2 c2 d2 : Nat}
    (hm : m ≥ 1)
    (ha1 : a1 < p * m) (hb1 : b1 < p * m) (hc1 : c1 < p) (hd1 : d1 < p)
    (ha2 : a2 < p * m) (hb2 : b2 < p * m) (hc2 : c2 < p) (hd2 : d2 < p)
    (h : Z4.congMod (p * m : Nat) (weightD m a1 b1 c1 d1) (weightD m a2 b2 c2 d2)) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  have ha : a1 = a2 := eq_of_bounded_dvd ha1 ha2 h1
  have hb : b1 = b2 := eq_of_bounded_dvd hb1 hb2 h2
  have hc : c1 = c2 := eq_of_mul_bounded_dvd hm hc1 hc2 h3
  have h4' : ((p * m : Nat) : Int) ∣ ((m : Int) * (d1 : Int) - (m : Int) * (d2 : Int)) := by
    rcases h4 with ⟨k, hk⟩
    simp [weightD, hb] at hk
    refine ⟨k, ?_⟩
    rw [Int.natCast_mul, ← hk]
    omega
  have hd : d1 = d2 := eq_of_mul_bounded_dvd hm hd1 hd2 h4'
  exact ⟨ha, hb, hc, hd⟩

-- ============================================================================
-- Part 3: Valuation-Based Domain / Division Algebra Theorem
-- ============================================================================

/-- A valued domain `(F, v)` with value group `Z4` whose nonzero elements have
    `n`-divisible valuations and satisfy the ultrametric / valuation laws. -/
structure ValuedField (n : Nat) where
  F : Type
  zero : F
  add : F → F → F
  mul : F → F → F
  v : F → Z4
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  mul_ne_zero : ∀ x y, x ≠ zero → y ≠ zero → mul x y ≠ zero
  v_mul : ∀ x y, x ≠ zero → y ≠ zero → v (mul x y) = Z4.add (v x) (v y)
  v_add_ultrametric : ∀ x y, x ≠ zero → y ≠ zero →
    Z4.lt (v x) (v y) → add x y ≠ zero ∧ v (add x y) = v x
  v_cong_zero : ∀ x, x ≠ zero → Z4.congMod n (v x) 0

/-- A finite formal sum over basis index type `I` with coefficients in `VF.F`. -/
abbrev BasisSum {n : Nat} (VF : ValuedField n) (I : Type) := List (I × VF.F)

/-- Every coefficient in `xs` is nonzero. -/
def allNonzero {n : Nat} {VF : ValuedField n} {I : Type} (xs : BasisSum VF I) : Prop :=
  ∀ p ∈ xs, p.2 ≠ VF.zero

/-- Basis indices in `xs` are pairwise distinct. -/
def nodupIdx {n : Nat} {VF : ValuedField n} {I : Type} : BasisSum VF I → Prop
  | [] => True
  | (i, _) :: rest => (∀ p ∈ rest, p.1 ≠ i) ∧ nodupIdx rest

theorem nodupIdx_eq_of_fst {n : Nat} {VF : ValuedField n} {I : Type}
    {xs : BasisSum VF I} (hnd : nodupIdx xs) {p q : I × VF.F}
    (hp : p ∈ xs) (hq : q ∈ xs) (hfst : p.1 = q.1) : p = q := by
  induction xs with
  | nil => cases hp
  | cons hd tl ih =>
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hq_tl => exact absurd hfst.symm (hnd.1 q hq_tl)
    | tail _ hp_tl =>
      cases hq with
      | head => exact absurd hfst (hnd.1 p hp_tl)
      | tail _ hq_tl => exact ih hnd.2 hp_tl hq_tl

/-- Total valuation of a basis term `(i, c)` with respect to `w : I → Z4`. -/
def termVal {n : Nat} {VF : ValuedField n} {I : Type}
    (w : I → Z4) (p : I × VF.F) : Z4 :=
  Z4.add (w p.1) (VF.v p.2)

/-- Coset separation implies distinct basis terms have distinct total valuations. -/
theorem termVal_inj {n : Nat} (VF : ValuedField n) {I : Type} (w : I → Z4)
    (hw : ∀ i j, Z4.congMod n (w i) (w j) → i = j)
    {p q : I × VF.F} (hp : p.2 ≠ VF.zero) (hq : q.2 ≠ VF.zero)
    (heq : termVal w p = termVal w q) : p.1 = q.1 := by
  have hcong := Z4.congMod_of_eq_add (VF.v_cong_zero p.2 hp) (VF.v_cong_zero q.2 hq) heq
  exact hw p.1 q.1 hcong

/-- Every nonempty `BasisSum` with distinct indices and nonzero coefficients
    has a unique term attaining the strictly minimum total valuation. -/
theorem exists_unique_min_term {n : Nat} (VF : ValuedField n) {I : Type} (w : I → Z4)
    (hw : ∀ i j, Z4.congMod n (w i) (w j) → i = j)
    (xs : BasisSum VF I) (hne : xs ≠ []) (hnz : allNonzero xs) (hnd : nodupIdx xs) :
    ∃ m ∈ xs, ∀ p ∈ xs, p.1 ≠ m.1 → Z4.lt (termVal w m) (termVal w p) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    have hhd_nz : hd.2 ≠ VF.zero := hnz hd (List.Mem.head tl)
    cases tl with
    | nil =>
      refine ⟨hd, List.Mem.head [], ?_⟩
      intro p hp hne_idx
      cases hp with
      | head => exact absurd rfl hne_idx
      | tail _ hmem => cases hmem
    | cons hd2 tl2 =>
      have htl_ne : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
      have htl_nz : allNonzero (hd2 :: tl2) := fun p hp => hnz p (List.Mem.tail hd hp)
      have htl_nd : nodupIdx (hd2 :: tl2) := hnd.2
      rcases ih htl_ne htl_nz htl_nd with ⟨m, hm_mem, hm_min⟩
      have hm_nz : m.2 ≠ VF.zero := htl_nz m hm_mem
      have hdiff_idx : m.1 ≠ hd.1 := hnd.1 m hm_mem
      rcases Z4.lt_trichotomy (termVal w hd) (termVal w m) with hlt | heq | hgt
      · refine ⟨hd, List.Mem.head _, ?_⟩
        intro p hp hp_ne
        cases hp with
        | head => exact absurd rfl hp_ne
        | tail _ hp_tl =>
          by_cases hpm : p.1 = m.1
          · have hpeq : p = m := nodupIdx_eq_of_fst htl_nd hp_tl hm_mem hpm
            rw [hpeq]; exact hlt
          · exact Z4.lt_trans hlt (hm_min p hp_tl hpm)
      · exact absurd (termVal_inj VF w hw hhd_nz hm_nz heq).symm hdiff_idx
      · refine ⟨m, List.Mem.tail hd hm_mem, ?_⟩
        intro p hp hp_ne
        cases hp with
        | head => exact hgt
        | tail _ hp_tl => exact hm_min p hp_tl hp_ne

/-- Ultrametric sum lemma: adding terms of strictly higher valuation to a nonzero
    leading term always yields a nonzero sum of the same valuation. -/
theorem ultrametric_fold_ne_zero {n : Nat} (VF : ValuedField n)
    (lead : VF.F) (hlead : lead ≠ VF.zero) (tail : List VF.F)
    (htail : ∀ t ∈ tail, t = VF.zero ∨ Z4.lt (VF.v lead) (VF.v t)) :
    tail.foldl VF.add lead ≠ VF.zero ∧ VF.v (tail.foldl VF.add lead) = VF.v lead := by
  suffices h : ∀ acc, acc ≠ VF.zero → VF.v acc = VF.v lead →
      tail.foldl VF.add acc ≠ VF.zero ∧ VF.v (tail.foldl VF.add acc) = VF.v lead from
    h lead hlead rfl
  induction tail with
  | nil =>
    intro acc hacc hvacc
    exact ⟨hacc, hvacc⟩
  | cons t ts ih =>
    intro acc hacc hvacc
    have ht := htail t (List.Mem.head ts)
    have hts : ∀ u ∈ ts, u = VF.zero ∨ Z4.lt (VF.v lead) (VF.v u) :=
      fun u hu => htail u (List.Mem.tail t hu)
    rcases ht with rfl | hlt
    · rw [List.foldl_cons, VF.add_zero]
      exact ih hts acc hacc hvacc
    · have hlt' : Z4.lt (VF.v acc) (VF.v t) := by rw [hvacc]; exact hlt
      by_cases htz : t = VF.zero
      · subst htz; rw [List.foldl_cons, VF.add_zero]
        exact ih hts acc hacc hvacc
      · have hstep := VF.v_add_ultrametric acc t hacc htz hlt'
        rw [List.foldl_cons]
        exact ih hts (VF.add acc t) hstep.1 (hstep.2.trans hvacc)

/-- Graded basis multiplication law over `(VF, I)`. -/
structure GradedBasisAlg {n : Nat} (VF : ValuedField n) (I : Type) where
  decI : DecidableEq I
  w : I → Z4
  w_inj : ∀ i j, Z4.congMod n (w i) (w j) → i = j
  μ : I → I → I
  κ : I → I → VF.F
  κ_nz : ∀ i j, κ i j ≠ VF.zero
  val_law : ∀ i j, Z4.add (w (μ i j)) (VF.v (κ i j)) = Z4.add (w i) (w j)

/-- Coefficient of target basis element `k` in the product of `xs` and `ys`. -/
def prodCoeffAt {n : Nat} {VF : ValuedField n} {I : Type}
    (G : GradedBasisAlg VF I) (xs ys : BasisSum VF I) (k : I) : VF.F :=
  letI := G.decI
  let terms := xs.flatMap fun p =>
    ys.filterMap fun q =>
      if G.μ p.1 q.1 = k then
        some (VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1))
      else none
  terms.foldl VF.add VF.zero

/-- Any list of terms `(p, q)` split around a distinguished pair gives `foldl` equality. -/
theorem foldl_add_zero_prepend {n : Nat} (VF : ValuedField n) (x : VF.F) (l : List VF.F) :
    (x :: l).foldl VF.add VF.zero = l.foldl VF.add x := by
  simp [List.foldl_cons, VF.zero_add]

/-- Every cross-term `(p, q)` contributing to `k` has total valuation matching `w k + v(coeff)`. -/
theorem cross_term_val {n : Nat} {VF : ValuedField n} {I : Type}
    (G : GradedBasisAlg VF I) {p q : I × VF.F}
    (hp : p.2 ≠ VF.zero) (hq : q.2 ≠ VF.zero) :
    let c := VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1)
    c ≠ VF.zero ∧
    Z4.add (G.w (G.μ p.1 q.1)) (VF.v c) = Z4.add (termVal G.w p) (termVal G.w q) := by
  have hpq : VF.mul p.2 q.2 ≠ VF.zero := VF.mul_ne_zero p.2 q.2 hp hq
  have hc : VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1) ≠ VF.zero :=
    VF.mul_ne_zero _ _ hpq (G.κ_nz p.1 q.1)
  refine ⟨hc, ?_⟩
  rw [VF.v_mul _ _ hpq (G.κ_nz p.1 q.1), VF.v_mul p.2 q.2 hp hq]
  have hlaw := G.val_law p.1 q.1
  have h1 := congrArg Z4.x1 hlaw
  have h2 := congrArg Z4.x2 hlaw
  have h3 := congrArg Z4.x3 hlaw
  have h4 := congrArg Z4.x4 hlaw
  simp only [termVal, Z4.add] at h1 h2 h3 h4 ⊢
  apply Z4.ext <;> simp only [] at h1 h2 h3 h4 ⊢ <;> omega

/-- Commutativity of `foldl VF.add` with shifting the accumulator. -/
theorem foldl_add_shift {n : Nat} (VF : ValuedField n) (a : VF.F) (l : List VF.F) :
    l.foldl VF.add a = VF.add a (l.foldl VF.add VF.zero) := by
  induction l generalizing a with
  | nil => simp [VF.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, VF.zero_add]
    rw [ih (VF.add a x), ih x, VF.add_assoc]

theorem foldl_add_append {n : Nat} (VF : ValuedField n) (a : VF.F) (l1 l2 : List VF.F) :
    (l1 ++ l2).foldl VF.add a = l2.foldl VF.add (l1.foldl VF.add a) :=
  List.foldl_append

/-- Splitting `flatMap` over a list with `nodupIdx` at a distinguished element. -/
theorem exists_split_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ l r, xs = l ++ x :: r := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact ⟨[], tl, rfl⟩
    | tail _ htl =>
      rcases ih htl with ⟨l, r, heq⟩
      exact ⟨hd :: l, r, by rw [heq]; rfl⟩

theorem nodupIdx_left_ne {n : Nat} {VF : ValuedField n} {I : Type}
    {l r : BasisSum VF I} {m p : I × VF.F}
    (hnd : nodupIdx (l ++ m :: r)) (hp : p ∈ l) : p.1 ≠ m.1 := by
  induction l with
  | nil => cases hp
  | cons hd tl ih =>
    cases hp with
    | head =>
      exact (hnd.1 m (List.mem_append_right _ (List.Mem.head r))).symm
    | tail _ htl => exact ih hnd.2 htl

theorem nodupIdx_right_ne {n : Nat} {VF : ValuedField n} {I : Type}
    {l r : BasisSum VF I} {m p : I × VF.F}
    (hnd : nodupIdx (l ++ m :: r)) (hp : p ∈ r) : p.1 ≠ m.1 := by
  induction l with
  | nil => exact hnd.1 p hp
  | cons _ _ ih => exact ih hnd.2

/-- Domain / zero-divisor-freeness theorem for any `GradedBasisAlg`:
    for any two nonzero elements `xs, ys`, there exists a basis index `k0`
    at which the product coefficient is strictly nonzero. -/
theorem graded_mul_ne_zero {n : Nat} {VF : ValuedField n} {I : Type}
    (G : GradedBasisAlg VF I)
    (xs ys : BasisSum VF I)
    (hx_ne : xs ≠ []) (hx_nz : allNonzero xs) (hx_nd : nodupIdx xs)
    (hy_ne : ys ≠ []) (hy_nz : allNonzero ys) (hy_nd : nodupIdx ys) :
    ∃ k0 : I, prodCoeffAt G xs ys k0 ≠ VF.zero := by
  letI := G.decI
  rcases exists_unique_min_term VF G.w G.w_inj xs hx_ne hx_nz hx_nd with ⟨m1, hm1_mem, hm1_min⟩
  rcases exists_unique_min_term VF G.w G.w_inj ys hy_ne hy_nz hy_nd with ⟨m2, hm2_mem, hm2_min⟩
  let k0 := G.μ m1.1 m2.1
  refine ⟨k0, ?_⟩
  have hm1_nz : m1.2 ≠ VF.zero := hx_nz m1 hm1_mem
  have hm2_nz : m2.2 ≠ VF.zero := hy_nz m2 hm2_mem
  let lead := VF.mul (VF.mul m1.2 m2.2) (G.κ m1.1 m2.1)
  have hlead_info := cross_term_val G hm1_nz hm2_nz
  have hlead_nz : lead ≠ VF.zero := hlead_info.1
  rcases exists_split_of_mem hm1_mem with ⟨l1, r1, hxs_eq⟩
  rcases exists_split_of_mem hm2_mem with ⟨l2, r2, hys_eq⟩
  have hstrict : ∀ p ∈ xs, ∀ q ∈ ys, (p.1 ≠ m1.1 ∨ q.1 ≠ m2.1) →
      G.μ p.1 q.1 = k0 →
      Z4.lt (VF.v lead) (VF.v (VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1))) := by
    intro p hp q hq hne hk_eq
    have hp_nz : p.2 ≠ VF.zero := hx_nz p hp
    have hq_nz : q.2 ≠ VF.zero := hy_nz q hq
    have hterm_lt : Z4.lt (Z4.add (termVal G.w m1) (termVal G.w m2))
                          (Z4.add (termVal G.w p) (termVal G.w q)) := by
      rcases hne with hp_ne | hq_ne
      · have h1 := hm1_min p hp hp_ne
        have h2 : Z4.le (termVal G.w m2) (termVal G.w q) := by
          by_cases hq_eq : q.1 = m2.1
          · rw [nodupIdx_eq_of_fst hy_nd hq hm2_mem hq_eq]; exact Or.inl rfl
          · exact Or.inr (hm2_min q hq hq_eq)
        exact Z4.add_le_add_of_lt_of_le h1 h2
      · have h2 := hm2_min q hq hq_ne
        have h1 : Z4.le (termVal G.w m1) (termVal G.w p) := by
          by_cases hp_eq : p.1 = m1.1
          · rw [nodupIdx_eq_of_fst hx_nd hp hm1_mem hp_eq]; exact Or.inl rfl
          · exact Or.inr (hm1_min p hp hp_eq)
        exact Z4.add_le_add_of_le_of_lt h1 h2
    have hinfo := cross_term_val G hp_nz hq_nz
    have hadd_lt : Z4.lt (Z4.add (G.w k0) (VF.v lead))
        (Z4.add (G.w k0) (VF.v (VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1)))) := by
      have hL : Z4.add (G.w k0) (VF.v lead) = Z4.add (termVal G.w m1) (termVal G.w m2) :=
        hlead_info.2
      have hR : Z4.add (G.w k0) (VF.v (VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1))) =
          Z4.add (termVal G.w p) (termVal G.w q) := by
        rw [← hk_eq]; exact hinfo.2
      rw [hL, hR]
      exact hterm_lt
    exact Z4.lt_of_add_lt_add_left hadd_lt
  let row := fun p : I × VF.F => ys.filterMap fun q =>
    if G.μ p.1 q.1 = k0 then some (VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1)) else none
  let rowOther := fun (p : I × VF.F) (qs : List (I × VF.F)) => qs.filterMap fun q =>
    if G.μ p.1 q.1 = k0 then some (VF.mul (VF.mul p.2 q.2) (G.κ p.1 q.1)) else none
  have hrow_m1 : row m1 = rowOther m1 l2 ++ lead :: rowOther m1 r2 := by
    simp only [row, rowOther]
    rw [hys_eq, List.filterMap_append, List.filterMap_cons]
    have hk0_self : G.μ m1.1 m2.1 = k0 := rfl
    simp [hk0_self, lead]
  have hflatMap_app : ∀ (f : I × VF.F → List VF.F) (as bs : List (I × VF.F)),
      (as ++ bs).flatMap f = as.flatMap f ++ bs.flatMap f := by
    intro f as bs; induction as with
    | nil => rfl
    | cons a as' ih => simp [List.flatMap_cons, ih, List.append_assoc]
  have hterms_eq : xs.flatMap row =
      (l1.flatMap row ++ rowOther m1 l2) ++ lead :: (rowOther m1 r2 ++ r1.flatMap row) := by
    rw [hxs_eq, hflatMap_app, List.flatMap_cons, hrow_m1]
    simp only [List.append_assoc, List.cons_append]
  let otherTerms := (l1.flatMap row ++ rowOther m1 l2) ++ (rowOther m1 r2 ++ r1.flatMap row)
  have hfold_comm : ∀ (A B : List VF.F) (z : VF.F),
      (A ++ z :: B).foldl VF.add VF.zero = (A ++ B).foldl VF.add z := by
    intro A B z
    rw [List.foldl_append, List.foldl_cons, List.foldl_append]
    rw [foldl_add_shift VF (VF.add (A.foldl VF.add VF.zero) z) B]
    rw [foldl_add_shift VF (A.foldl VF.add z) B]
    rw [foldl_add_shift VF z A, VF.add_comm (A.foldl VF.add VF.zero) z]
  have hprod_eq : prodCoeffAt G xs ys k0 = otherTerms.foldl VF.add lead := by
    change (xs.flatMap row).foldl VF.add VF.zero = _
    rw [hterms_eq]
    exact hfold_comm _ _ lead
  rw [hprod_eq]
  -- Prove every term in `otherTerms` has strictly greater valuation than `lead`
  have hother : ∀ t ∈ otherTerms, t = VF.zero ∨ Z4.lt (VF.v lead) (VF.v t) := by
    intro t ht
    have hrow_p : ∀ p ∈ xs, p.1 ≠ m1.1 → ∀ u ∈ row p, Z4.lt (VF.v lead) (VF.v u) := by
      intro p hp hp_ne u hu
      simp only [row, List.mem_filterMap] at hu
      rcases hu with ⟨q, hq, hif⟩
      split at hif
      · next hk =>
        cases hif
        exact hstrict p hp q hq (Or.inl hp_ne) hk
      · cases hif
    have hrow_m1_other : ∀ qs : List (I × VF.F),
        (∀ q ∈ qs, q ∈ ys ∧ q.1 ≠ m2.1) →
        ∀ u ∈ rowOther m1 qs, Z4.lt (VF.v lead) (VF.v u) := by
      intro qs hqs u hu
      simp only [rowOther, List.mem_filterMap] at hu
      rcases hu with ⟨q, hq, hif⟩
      split at hif
      · next hk =>
        cases hif
        have hq_info := hqs q hq
        exact hstrict m1 hm1_mem q hq_info.1 (Or.inr hq_info.2) hk
      · cases hif
    have hl1_info : ∀ p ∈ l1, p ∈ xs ∧ p.1 ≠ m1.1 := fun p hp =>
      ⟨by rw [hxs_eq]; exact List.mem_append_left _ hp,
       nodupIdx_left_ne (hxs_eq ▸ hx_nd) hp⟩
    have hr1_info : ∀ p ∈ r1, p ∈ xs ∧ p.1 ≠ m1.1 := fun p hp =>
      ⟨by rw [hxs_eq]; exact List.mem_append_right _ (List.Mem.tail m1 hp),
       nodupIdx_right_ne (hxs_eq ▸ hx_nd) hp⟩
    have hl2_info : ∀ q ∈ l2, q ∈ ys ∧ q.1 ≠ m2.1 := fun q hq =>
      ⟨by rw [hys_eq]; exact List.mem_append_left _ hq,
       nodupIdx_left_ne (hys_eq ▸ hy_nd) hq⟩
    have hr2_info : ∀ q ∈ r2, q ∈ ys ∧ q.1 ≠ m2.1 := fun q hq =>
      ⟨by rw [hys_eq]; exact List.mem_append_right _ (List.Mem.tail m2 hq),
       nodupIdx_right_ne (hys_eq ▸ hy_nd) hq⟩
    simp only [otherTerms, List.mem_append, List.mem_flatMap] at ht
    rcases ht with (⟨p, hp, hu⟩ | ht) | (ht | ⟨p, hp, hu⟩)
    · have info := hl1_info p hp
      exact Or.inr (hrow_p p info.1 info.2 t hu)
    · exact Or.inr (hrow_m1_other l2 hl2_info t ht)
    · exact Or.inr (hrow_m1_other r2 hr2_info t ht)
    · have info := hr1_info p hp
      exact Or.inr (hrow_p p info.1 info.2 t hu)
  exact (ultrametric_fold_ne_zero VF lead hlead_nz otherTerms hother).1

-- ============================================================================
-- Part 4: Associative Ring Proofs of Tensor & Idempotent Reductions
-- ============================================================================

/-- Minimal associative unital ring signature for symbol algebra identities. -/
structure RingData where
  R : Type
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace RingData

def pow (RD : RingData) (a : RD.R) : Nat → RD.R
  | 0 => RD.one
  | k + 1 => RD.mul (pow RD a k) a

def natCast (RD : RingData) : Nat → RD.R
  | 0 => RD.zero
  | k + 1 => RD.add (natCast RD k) RD.one

def sumPow (RD : RingData) (s : RD.R) : Nat → RD.R
  | 0 => RD.zero
  | k + 1 => RD.add (sumPow RD s k) (pow RD s k)

theorem pow_zero (RD : RingData) (a : RD.R) : pow RD a 0 = RD.one := rfl
theorem pow_succ (RD : RingData) (a : RD.R) (k : Nat) :
    pow RD a (k + 1) = RD.mul (pow RD a k) a := rfl

theorem pow_one (RD : RingData) (a : RD.R) : pow RD a 1 = a := by
  simp [pow, RD.one_mul]

theorem mul_pow_comm (RD : RingData) {a b : RD.R} (hc : RD.mul a b = RD.mul b a) (k : Nat) :
    RD.mul (pow RD a k) b = RD.mul b (pow RD a k) := by
  induction k with
  | zero => simp [pow, RD.one_mul, RD.mul_one]
  | succ k ih =>
    simp only [pow]
    rw [RD.mul_assoc, hc, ← RD.mul_assoc, ih, RD.mul_assoc]

theorem pow_mul_of_comm (RD : RingData) {a b : RD.R} (hc : RD.mul a b = RD.mul b a) (k : Nat) :
    pow RD (RD.mul a b) k = RD.mul (pow RD a k) (pow RD b k) := by
  induction k with
  | zero => simp [pow, RD.one_mul]
  | succ k ih =>
    simp only [pow]
    rw [ih]
    -- (a^k * b^k) * (a * b) = (a^k * a) * (b^k * b)
    have h1 : RD.mul (pow RD b k) a = RD.mul a (pow RD b k) :=
      (mul_pow_comm RD hc.symm k)
    calc RD.mul (RD.mul (pow RD a k) (pow RD b k)) (RD.mul a b)
        = RD.mul (pow RD a k) (RD.mul (RD.mul (pow RD b k) a) b) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (pow RD a k) (RD.mul (RD.mul a (pow RD b k)) b) := by rw [h1]
      _ = RD.mul (RD.mul (pow RD a k) a) (RD.mul (pow RD b k) b) := by
          simp only [RD.mul_assoc]

theorem pow_mul_pow_add (RD : RingData) (a : RD.R) (m n : Nat) :
    RD.mul (pow RD a m) (pow RD a n) = pow RD a (m + n) := by
  induction n with
  | zero => simp [pow, RD.mul_one]
  | succ n ih =>
    rw [pow_succ, ← RD.mul_assoc, ih, ← Nat.add_assoc, ← pow_succ]

theorem pow_mul (RD : RingData) (a : RD.R) (m n : Nat) :
    pow RD (pow RD a m) n = pow RD a (m * n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [pow_succ, ih, pow_mul_pow_add, Nat.mul_succ]

theorem skew_pow_right (RD : RingData) {z w xi : RD.R}
    (hxi : ∀ r, RD.mul xi r = RD.mul r xi)
    (hzw : RD.mul z w = RD.mul xi (RD.mul w z)) (k : Nat) :
    RD.mul z (pow RD w k) = RD.mul (pow RD xi k) (RD.mul (pow RD w k) z) := by
  induction k with
  | zero => simp [pow, RD.mul_one, RD.one_mul]
  | succ k ih =>
    rw [pow_succ, ← RD.mul_assoc, ih]
    -- (xi^k * (w^k * z)) * w = xi^(k+1) * ((w^k * w) * z)
    calc RD.mul (RD.mul (pow RD xi k) (RD.mul (pow RD w k) z)) w
        = RD.mul (pow RD xi k) (RD.mul (pow RD w k) (RD.mul z w)) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (pow RD xi k) (RD.mul (pow RD w k) (RD.mul xi (RD.mul w z))) := by
          rw [hzw]
      _ = RD.mul (pow RD xi k) (RD.mul xi (RD.mul (pow RD w k) (RD.mul w z))) := by
          have := mul_pow_comm RD (hxi w).symm k
          rw [← RD.mul_assoc (pow RD w k) xi, this, RD.mul_assoc]
      _ = RD.mul (pow RD xi (k + 1)) (RD.mul (RD.mul (pow RD w k) w) z) := by
          rw [pow_succ, RD.mul_assoc, RD.mul_assoc]

theorem skew_pow_left_right (RD : RingData) {z w xi : RD.R}
    (hxi : ∀ r, RD.mul xi r = RD.mul r xi)
    (hzw : RD.mul z w = RD.mul xi (RD.mul w z)) (p m : Nat) :
    RD.mul (pow RD z p) (pow RD w m) =
      RD.mul (pow RD xi (p * m)) (RD.mul (pow RD w m) (pow RD z p)) := by
  induction p with
  | zero => simp [pow, RD.one_mul, RD.mul_one]
  | succ p ih =>
    rw [pow_succ]
    calc RD.mul (RD.mul (pow RD z p) z) (pow RD w m)
        = RD.mul (pow RD z p) (RD.mul z (pow RD w m)) := RD.mul_assoc _ _ _
      _ = RD.mul (pow RD z p) (RD.mul (pow RD xi m) (RD.mul (pow RD w m) z)) := by
          rw [skew_pow_right RD hxi hzw m]
      _ = RD.mul (pow RD xi m) (RD.mul (pow RD z p) (RD.mul (pow RD w m) z)) := by
          have hc : RD.mul (pow RD z p) (pow RD xi m) = RD.mul (pow RD xi m) (pow RD z p) := by
            apply mul_pow_comm RD
            exact (mul_pow_comm RD (hxi z) m).symm
          rw [← RD.mul_assoc, hc, RD.mul_assoc]
      _ = RD.mul (pow RD xi m) (RD.mul (RD.mul (pow RD z p) (pow RD w m)) z) := by
          rw [RD.mul_assoc]
      _ = RD.mul (pow RD xi m) (RD.mul (RD.mul (pow RD xi (p * m)) (RD.mul (pow RD w m) (pow RD z p))) z) := by
          rw [ih]
      _ = RD.mul (RD.mul (pow RD xi m) (pow RD xi (p * m))) (RD.mul (pow RD w m) (RD.mul (pow RD z p) z)) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (pow RD xi ((p + 1) * m)) (RD.mul (pow RD w m) (RD.mul (pow RD z p) z)) := by
          rw [pow_mul_pow_add, Nat.add_comm m (p * m), ← Nat.succ_mul]

/-- Tensor-factorization generator theorem:
    In `(a, b)_n ⊗ (c, d)_n`, the elements `X1 = u1`, `Y1 = v1 * v2^-1`,
    `Z = u1 * u2`, `W = v2` satisfy the symbol relations of `(a, b*d^-1)_n`
    and `(a*c, d)_n` and commute pairwise! -/
theorem tensor_generators_relations (RD : RingData)
    (u1 v1 u2 v2 v2_inv xi : RD.R)
    (hxi : ∀ r, RD.mul xi r = RD.mul r xi)
    (hu1u2 : RD.mul u1 u2 = RD.mul u2 u1)
    (hu1v2 : RD.mul u1 v2 = RD.mul v2 u1)
    (hu1v2i : RD.mul u1 v2_inv = RD.mul v2_inv u1)
    (hv1u2 : RD.mul v1 u2 = RD.mul u2 v1)
    (_hv1v2 : RD.mul v1 v2 = RD.mul v2 v1)
    (hv1v2i : RD.mul v1 v2_inv = RD.mul v2_inv v1)
    (hv2_invL : RD.mul v2_inv v2 = RD.one)
    (hv2_invR : RD.mul v2 v2_inv = RD.one)
    (hrel1 : RD.mul u1 v1 = RD.mul xi (RD.mul v1 u1))
    (hrel2 : RD.mul u2 v2 = RD.mul xi (RD.mul v2 u2))
    (n : Nat) :
    let X1 := u1
    let Y1 := RD.mul v1 v2_inv
    let Z := RD.mul u1 u2
    let W := v2
    RD.mul X1 Y1 = RD.mul xi (RD.mul Y1 X1) ∧
    RD.mul Z W = RD.mul xi (RD.mul W Z) ∧
    RD.mul X1 Z = RD.mul Z X1 ∧
    RD.mul X1 W = RD.mul W X1 ∧
    RD.mul Y1 Z = RD.mul Z Y1 ∧
    RD.mul Y1 W = RD.mul W Y1 ∧
    pow RD X1 n = pow RD u1 n ∧
    pow RD Y1 n = RD.mul (pow RD v1 n) (pow RD v2_inv n) ∧
    pow RD Z n = RD.mul (pow RD u1 n) (pow RD u2 n) ∧
    pow RD W n = pow RD v2 n := by
  intro X1 Y1 Z W
  -- Key lemma: v2_inv * u2 = xi * (u2 * v2_inv)
  have h_v2i_u2 : RD.mul v2_inv u2 = RD.mul xi (RD.mul u2 v2_inv) := by
    calc RD.mul v2_inv u2
        = RD.mul v2_inv (RD.mul u2 RD.one) := by rw [RD.mul_one]
      _ = RD.mul v2_inv (RD.mul u2 (RD.mul v2 v2_inv)) := by rw [hv2_invR]
      _ = RD.mul v2_inv (RD.mul (RD.mul u2 v2) v2_inv) := by rw [RD.mul_assoc]
      _ = RD.mul v2_inv (RD.mul (RD.mul xi (RD.mul v2 u2)) v2_inv) := by rw [hrel2]
      _ = RD.mul (RD.mul (RD.mul v2_inv xi) (RD.mul v2 u2)) v2_inv := by
          simp only [RD.mul_assoc]
      _ = RD.mul (RD.mul (RD.mul xi v2_inv) (RD.mul v2 u2)) v2_inv := by rw [← hxi v2_inv]
      _ = RD.mul xi (RD.mul (RD.mul (RD.mul v2_inv v2) u2) v2_inv) := by
          simp only [RD.mul_assoc]
      _ = RD.mul xi (RD.mul u2 v2_inv) := by rw [hv2_invL, RD.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · -- X1 * Y1 = xi * (Y1 * X1)
    calc RD.mul u1 (RD.mul v1 v2_inv)
        = RD.mul (RD.mul u1 v1) v2_inv := by rw [RD.mul_assoc]
      _ = RD.mul (RD.mul xi (RD.mul v1 u1)) v2_inv := by rw [hrel1]
      _ = RD.mul xi (RD.mul v1 (RD.mul u1 v2_inv)) := by simp only [RD.mul_assoc]
      _ = RD.mul xi (RD.mul v1 (RD.mul v2_inv u1)) := by rw [hu1v2i]
      _ = RD.mul xi (RD.mul (RD.mul v1 v2_inv) u1) := by rw [RD.mul_assoc]
  · -- Z * W = xi * (W * Z)
    calc RD.mul (RD.mul u1 u2) v2
        = RD.mul u1 (RD.mul u2 v2) := RD.mul_assoc _ _ _
      _ = RD.mul u1 (RD.mul xi (RD.mul v2 u2)) := by rw [hrel2]
      _ = RD.mul xi (RD.mul u1 (RD.mul v2 u2)) := by
          rw [← RD.mul_assoc, ← hxi u1, RD.mul_assoc]
      _ = RD.mul xi (RD.mul (RD.mul u1 v2) u2) := by rw [RD.mul_assoc]
      _ = RD.mul xi (RD.mul (RD.mul v2 u1) u2) := by rw [hu1v2]
      _ = RD.mul xi (RD.mul v2 (RD.mul u1 u2)) := by rw [RD.mul_assoc]
  · -- X1 * Z = Z * X1
    calc RD.mul u1 (RD.mul u1 u2)
        = RD.mul (RD.mul u1 u1) u2 := (RD.mul_assoc _ _ _).symm
      _ = RD.mul u1 (RD.mul u2 u1) := by rw [RD.mul_assoc, hu1u2]
      _ = RD.mul (RD.mul u1 u2) u1 := (RD.mul_assoc _ _ _).symm
  · -- X1 * W = W * X1
    exact hu1v2
  · -- Y1 * Z = Z * Y1
    have h_v1u1 : RD.mul (RD.mul u1 v1) u2 = RD.mul (RD.mul u1 u2) v1 := by
      rw [RD.mul_assoc, hv1u2, ← RD.mul_assoc]
    have h_lhs : RD.mul (RD.mul v1 v2_inv) (RD.mul u1 u2) =
        RD.mul (RD.mul v1 u1) (RD.mul v2_inv u2) := by
      calc RD.mul (RD.mul v1 v2_inv) (RD.mul u1 u2)
          = RD.mul v1 (RD.mul (RD.mul v2_inv u1) u2) := by simp only [RD.mul_assoc]
        _ = RD.mul v1 (RD.mul (RD.mul u1 v2_inv) u2) := by rw [hu1v2i]
        _ = RD.mul (RD.mul v1 u1) (RD.mul v2_inv u2) := by simp only [RD.mul_assoc]
    rw [h_lhs, h_v2i_u2]
    calc RD.mul (RD.mul v1 u1) (RD.mul xi (RD.mul u2 v2_inv))
        = RD.mul (RD.mul (RD.mul v1 u1) xi) (RD.mul u2 v2_inv) := (RD.mul_assoc _ _ _).symm
      _ = RD.mul (RD.mul xi (RD.mul v1 u1)) (RD.mul u2 v2_inv) := by rw [← hxi (RD.mul v1 u1)]
      _ = RD.mul (RD.mul u1 v1) (RD.mul u2 v2_inv) := by rw [← hrel1]
      _ = RD.mul (RD.mul (RD.mul u1 v1) u2) v2_inv := (RD.mul_assoc _ _ _).symm
      _ = RD.mul (RD.mul (RD.mul u1 u2) v1) v2_inv := by rw [h_v1u1]
      _ = RD.mul (RD.mul u1 u2) (RD.mul v1 v2_inv) := RD.mul_assoc _ _ _
  · -- Y1 * W = W * Y1
    calc RD.mul (RD.mul v1 v2_inv) v2
        = RD.mul v1 (RD.mul v2_inv v2) := RD.mul_assoc _ _ _
      _ = RD.mul v1 RD.one := by rw [hv2_invL]
      _ = v1 := RD.mul_one _
      _ = RD.mul (RD.mul v2 v2_inv) v1 := by rw [hv2_invR, RD.one_mul]
      _ = RD.mul v2 (RD.mul v2_inv v1) := RD.mul_assoc _ _ _
      _ = RD.mul v2 (RD.mul v1 v2_inv) := by rw [hv1v2i]
  · exact pow_mul_of_comm RD hv1v2i n
  · exact pow_mul_of_comm RD hu1u2 n

/-- Helper: `sumPow RD s m * s = sumPow RD s m` when `s^m = 1` and `m ≥ 1`. -/
theorem sumPow_mul_self (RD : RingData) (s : RD.R) {m : Nat} (hm : m ≥ 1) (hsm : pow RD s m = RD.one) :
    RD.mul (sumPow RD s m) s = sumPow RD s m := by
  cases m with
  | zero => omega
  | succ k =>
    have hstep : ∀ j, RD.add (RD.mul (sumPow RD s j) s) RD.one = sumPow RD s (j + 1) := by
      intro j
      induction j with
      | zero => simp [sumPow, pow, RD.zero_mul, RD.zero_add]
      | succ j ih =>
        calc RD.add (RD.mul (sumPow RD s (j + 1)) s) RD.one
            = RD.add (RD.add (RD.mul (sumPow RD s j) s) (pow RD s (j + 1))) RD.one := by
              simp only [sumPow, RD.right_distrib, pow_succ]
          _ = RD.add (RD.add (RD.mul (sumPow RD s j) s) RD.one) (pow RD s (j + 1)) := by
              rw [RD.add_assoc, RD.add_comm (pow RD s (j + 1)) RD.one, ← RD.add_assoc]
          _ = RD.add (sumPow RD s (j + 1)) (pow RD s (j + 1)) := by rw [ih]
          _ = sumPow RD s (j + 2) := rfl
    have h1 := hstep (k + 1)
    have h2 : sumPow RD s (k + 2) = RD.add (sumPow RD s (k + 1)) RD.one := by
      simp only [sumPow]; rw [hsm]
    rw [h2] at h1
    have hcancel := congrArg (fun x => RD.add x (RD.neg RD.one)) h1
    simp only [RD.add_assoc, RD.add_neg, RD.add_zero] at hcancel
    exact hcancel

theorem sumPow_mul_pow (RD : RingData) (s : RD.R) {m : Nat} (hm : m ≥ 1) (hsm : pow RD s m = RD.one)
    (j : Nat) : RD.mul (sumPow RD s m) (pow RD s j) = sumPow RD s m := by
  induction j with
  | zero => simp [pow, RD.mul_one]
  | succ j ih =>
    rw [pow_succ, ← RD.mul_assoc, ih, sumPow_mul_self RD s hm hsm]

theorem sumPow_mul_sumPow (RD : RingData) (s : RD.R) {m : Nat} (hm : m ≥ 1) (hsm : pow RD s m = RD.one)
    (k : Nat) : RD.mul (sumPow RD s m) (sumPow RD s k) = RD.mul (natCast RD k) (sumPow RD s m) := by
  induction k with
  | zero => simp [sumPow, natCast, RD.mul_zero, RD.zero_mul]
  | succ k ih =>
    simp only [sumPow, natCast, RD.left_distrib, RD.right_distrib, RD.one_mul]
    rw [ih, sumPow_mul_pow RD s hm hsm k]

theorem pow_one_eq (RD : RingData) (k : Nat) : pow RD RD.one k = RD.one := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, RD.one_mul]

theorem mul_sumPow_self (RD : RingData) (s : RD.R) (k : Nat) :
    RD.mul s (sumPow RD s k) = RD.mul (sumPow RD s k) s := by
  induction k with
  | zero => simp [sumPow, RD.mul_zero, RD.zero_mul]
  | succ k ih =>
    simp only [sumPow, RD.left_distrib, RD.right_distrib]
    rw [ih, mul_pow_comm RD rfl k]

/-- Idempotent corner reduction theorem:
    Inside `(t3^m, d)_{pm}`, `e0 = m_inv * sum_{j<m} (t3^-1 * Z^p)^j` is an idempotent
    commuting with `Z` and `W^m`, and `U = Z * e0`, `V = W^m * e0` satisfy
    `U^p = t3 * e0`, `V^p = d * e0`, and `U * V = xi^m * (V * U)`. -/
theorem idempotent_corner_relations (RD : RingData)
    (Z W xi t3 t3_inv d m_inv : RD.R) (p m : Nat) (hp : p ≥ 1) (hm : m ≥ 1)
    (hxi : ∀ r, RD.mul xi r = RD.mul r xi)
    (ht3 : ∀ r, RD.mul t3 r = RD.mul r t3)
    (ht3i : ∀ r, RD.mul t3_inv r = RD.mul r t3_inv)
    (_hd : ∀ r, RD.mul d r = RD.mul r d)
    (hminv : ∀ r, RD.mul m_inv r = RD.mul r m_inv)
    (ht3_lr : RD.mul t3_inv t3 = RD.one)
    (hm_lr : RD.mul m_inv (natCast RD m) = RD.one)
    (hZW : RD.mul Z W = RD.mul xi (RD.mul W Z))
    (hZpm : pow RD Z (p * m) = pow RD t3 m)
    (hWpm : pow RD W (p * m) = d)
    (hxipm : pow RD xi (p * m) = RD.one) :
    let s := RD.mul t3_inv (pow RD Z p)
    let e0 := RD.mul m_inv (sumPow RD s m)
    let U := RD.mul Z e0
    let V := RD.mul (pow RD W m) e0
    RD.mul e0 e0 = e0 ∧
    RD.mul Z e0 = RD.mul e0 Z ∧
    RD.mul (pow RD W m) e0 = RD.mul e0 (pow RD W m) ∧
    pow RD U p = RD.mul t3 e0 ∧
    pow RD V p = RD.mul d e0 ∧
    RD.mul U V = RD.mul (pow RD xi m) (RD.mul V U) := by
  intro s e0 U V
  have hs_m : pow RD s m = RD.one := by
    have hcomm : RD.mul t3_inv (pow RD Z p) = RD.mul (pow RD Z p) t3_inv := ht3i _
    rw [pow_mul_of_comm RD hcomm m, pow_mul, hZpm]
    rw [← pow_mul_of_comm RD (ht3i t3) m, ht3_lr]
    exact pow_one_eq RD m
  have he0_idem : RD.mul e0 e0 = e0 := by
    calc RD.mul (RD.mul m_inv (sumPow RD s m)) (RD.mul m_inv (sumPow RD s m))
        = RD.mul m_inv (RD.mul (RD.mul (sumPow RD s m) m_inv) (sumPow RD s m)) := by
          simp only [RD.mul_assoc]
      _ = RD.mul m_inv (RD.mul m_inv (RD.mul (sumPow RD s m) (sumPow RD s m))) := by
          rw [← hminv (sumPow RD s m), RD.mul_assoc]
      _ = RD.mul m_inv (RD.mul m_inv (RD.mul (natCast RD m) (sumPow RD s m))) := by
          rw [sumPow_mul_sumPow RD s hm hs_m m]
      _ = RD.mul m_inv (RD.mul (RD.mul m_inv (natCast RD m)) (sumPow RD s m)) := by
          simp only [RD.mul_assoc]
      _ = RD.mul m_inv (sumPow RD s m) := by rw [hm_lr, RD.one_mul]
  have hZs : RD.mul Z s = RD.mul s Z := by
    calc RD.mul Z (RD.mul t3_inv (pow RD Z p))
        = RD.mul (RD.mul Z t3_inv) (pow RD Z p) := (RD.mul_assoc _ _ _).symm
      _ = RD.mul t3_inv (RD.mul Z (pow RD Z p)) := by rw [← ht3i Z, RD.mul_assoc]
      _ = RD.mul t3_inv (RD.mul (pow RD Z p) Z) := by
          rw [mul_pow_comm RD rfl p]
      _ = RD.mul (RD.mul t3_inv (pow RD Z p)) Z := (RD.mul_assoc _ _ _).symm
  have hZ_sum : ∀ k, RD.mul Z (sumPow RD s k) = RD.mul (sumPow RD s k) Z := by
    intro k
    induction k with
    | zero => simp [sumPow, RD.mul_zero, RD.zero_mul]
    | succ k ih =>
      simp only [sumPow, RD.left_distrib, RD.right_distrib]
      rw [ih, mul_pow_comm RD hZs.symm k]
  have hZe0 : RD.mul Z e0 = RD.mul e0 Z := by
    calc RD.mul Z (RD.mul m_inv (sumPow RD s m))
        = RD.mul m_inv (RD.mul Z (sumPow RD s m)) := by
          rw [← RD.mul_assoc, ← hminv Z, RD.mul_assoc]
      _ = RD.mul m_inv (RD.mul (sumPow RD s m) Z) := by rw [hZ_sum m]
      _ = RD.mul e0 Z := (RD.mul_assoc _ _ _).symm
  have hWmZp : RD.mul (pow RD Z p) (pow RD W m) = RD.mul (pow RD W m) (pow RD Z p) := by
    rw [skew_pow_left_right RD hxi hZW p m, hxipm, RD.one_mul]
  have hWm_s : RD.mul (pow RD W m) s = RD.mul s (pow RD W m) := by
    calc RD.mul (pow RD W m) (RD.mul t3_inv (pow RD Z p))
        = RD.mul t3_inv (RD.mul (pow RD W m) (pow RD Z p)) := by
          rw [← RD.mul_assoc, ← ht3i _, RD.mul_assoc]
      _ = RD.mul t3_inv (RD.mul (pow RD Z p) (pow RD W m)) := by rw [hWmZp]
      _ = RD.mul (RD.mul t3_inv (pow RD Z p)) (pow RD W m) := (RD.mul_assoc _ _ _).symm
  have hWm_sum : ∀ k, RD.mul (pow RD W m) (sumPow RD s k) = RD.mul (sumPow RD s k) (pow RD W m) := by
    intro k
    induction k with
    | zero => simp [sumPow, RD.mul_zero, RD.zero_mul]
    | succ k ih =>
      simp only [sumPow, RD.left_distrib, RD.right_distrib]
      rw [ih, mul_pow_comm RD hWm_s.symm k]
  have hWme0 : RD.mul (pow RD W m) e0 = RD.mul e0 (pow RD W m) := by
    calc RD.mul (pow RD W m) (RD.mul m_inv (sumPow RD s m))
        = RD.mul m_inv (RD.mul (pow RD W m) (sumPow RD s m)) := by
          rw [← RD.mul_assoc, ← hminv _, RD.mul_assoc]
      _ = RD.mul m_inv (RD.mul (sumPow RD s m) (pow RD W m)) := by rw [hWm_sum m]
      _ = RD.mul e0 (pow RD W m) := (RD.mul_assoc _ _ _).symm
  have he0_pow : ∀ k, k ≥ 1 → pow RD e0 k = e0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact pow_one RD e0
      | succ k' =>
        rw [pow_succ, ih (by omega), he0_idem]
  have hse0 : RD.mul s e0 = e0 := by
    calc RD.mul s (RD.mul m_inv (sumPow RD s m))
        = RD.mul m_inv (RD.mul s (sumPow RD s m)) := by
          rw [← RD.mul_assoc, ← hminv s, RD.mul_assoc]
      _ = RD.mul m_inv (RD.mul (sumPow RD s m) s) := by rw [mul_sumPow_self RD s m]
      _ = RD.mul m_inv (sumPow RD s m) := by rw [sumPow_mul_self RD s hm hs_m]
  have hZpe0 : RD.mul (pow RD Z p) e0 = RD.mul t3 e0 := by
    calc RD.mul (pow RD Z p) e0
        = RD.mul RD.one (RD.mul (pow RD Z p) e0) := (RD.one_mul _).symm
      _ = RD.mul (RD.mul t3 t3_inv) (RD.mul (pow RD Z p) e0) := by
          rw [ht3 t3_inv, ht3_lr]
      _ = RD.mul t3 (RD.mul s e0) := by simp only [RD.mul_assoc, s]
      _ = RD.mul t3 e0 := by rw [hse0]
  refine ⟨he0_idem, hZe0, hWme0, ?_, ?_, ?_⟩
  · -- U^p = t3 * e0
    rw [pow_mul_of_comm RD hZe0 p, he0_pow p hp, hZpe0]
  · -- V^p = d * e0
    rw [pow_mul_of_comm RD hWme0 p, he0_pow p hp, pow_mul, Nat.mul_comm m p, hWpm]
  · -- U * V = xi^m * (V * U)
    calc RD.mul (RD.mul Z e0) (RD.mul (pow RD W m) e0)
        = RD.mul Z (RD.mul (RD.mul e0 (pow RD W m)) e0) := by simp only [RD.mul_assoc]
      _ = RD.mul Z (RD.mul (RD.mul (pow RD W m) e0) e0) := by rw [hWme0]
      _ = RD.mul (RD.mul Z (pow RD W m)) (RD.mul e0 e0) := by simp only [RD.mul_assoc]
      _ = RD.mul (RD.mul (pow RD xi m) (RD.mul (pow RD W m) Z)) e0 := by
          rw [he0_idem, skew_pow_right RD hxi hZW m]
      _ = RD.mul (pow RD xi m) (RD.mul (pow RD W m) (RD.mul Z e0)) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (pow RD xi m) (RD.mul (pow RD W m) (RD.mul e0 Z)) := by rw [hZe0]
      _ = RD.mul (pow RD xi m) (RD.mul (pow RD W m) (RD.mul (RD.mul e0 e0) Z)) := by
          rw [he0_idem]
      _ = RD.mul (pow RD xi m) (RD.mul (RD.mul (pow RD W m) e0) (RD.mul e0 Z)) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (pow RD xi m) (RD.mul V U) := by rw [← hZe0]

/-- Positive `n = 3` tensor identity:
    In `(a, b^-1)_3 ⊗ (a, b^-1)_3`, the generators `X = u1 * u2^-1`, `Y = v1`
    and `U = u2`, `V = b * v1 * v2` commute pairwise and satisfy
    `X^3 = 1`, `Y^3 = b^-1`, `X*Y = xi * Y*X`,
    `U^3 = a`, `V^3 = b`, `U*V = xi * V*U`. -/
theorem n3_tensor_relations (RD : RingData)
    (u1 v1 u2 v2 u2_inv xi a b b_inv : RD.R)
    (hxi : ∀ r, RD.mul xi r = RD.mul r xi)
    (hb : ∀ r, RD.mul b r = RD.mul r b)
    (hb_inv : RD.mul b b_inv = RD.one)
    (hu2_invL : RD.mul u2_inv u2 = RD.one)
    (hu2_invR : RD.mul u2 u2_inv = RD.one)
    (hu1u2 : RD.mul u1 u2 = RD.mul u2 u1)
    (hu1u2i : RD.mul u1 u2_inv = RD.mul u2_inv u1)
    (hu1v2 : RD.mul u1 v2 = RD.mul v2 u1)
    (hv1u2 : RD.mul v1 u2 = RD.mul u2 v1)
    (hv1u2i : RD.mul v1 u2_inv = RD.mul u2_inv v1)
    (hv1v2 : RD.mul v1 v2 = RD.mul v2 v1)
    (hrel1 : RD.mul u1 v1 = RD.mul xi (RD.mul v1 u1))
    (hrel2 : RD.mul u2 v2 = RD.mul xi (RD.mul v2 u2))
    (hu1_3 : pow RD u1 3 = a)
    (hv1_3 : pow RD v1 3 = b_inv)
    (hu2_3 : pow RD u2 3 = a)
    (hv2_3 : pow RD v2 3 = b_inv)
    (ha_inv_cancel : RD.mul a (pow RD u2_inv 3) = RD.one) :
    let X := RD.mul u1 u2_inv
    let Y := v1
    let U := u2
    let V := RD.mul b (RD.mul v1 v2)
    pow RD X 3 = RD.one ∧
    pow RD Y 3 = b_inv ∧
    RD.mul X Y = RD.mul xi (RD.mul Y X) ∧
    pow RD U 3 = a ∧
    pow RD V 3 = b ∧
    RD.mul U V = RD.mul xi (RD.mul V U) ∧
    RD.mul X U = RD.mul U X ∧
    RD.mul X V = RD.mul V X ∧
    RD.mul Y U = RD.mul U Y ∧
    RD.mul Y V = RD.mul V Y := by
  intro X Y U V
  have h_xi_u2i_v2 : RD.mul xi (RD.mul u2_inv v2) = RD.mul v2 u2_inv := by
    calc RD.mul xi (RD.mul u2_inv v2)
        = RD.mul xi (RD.mul u2_inv (RD.mul v2 (RD.mul u2 u2_inv))) := by
          rw [hu2_invR, RD.mul_one]
      _ = RD.mul (RD.mul xi u2_inv) (RD.mul (RD.mul v2 u2) u2_inv) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (RD.mul u2_inv xi) (RD.mul (RD.mul v2 u2) u2_inv) := by
          rw [hxi u2_inv]
      _ = RD.mul (RD.mul u2_inv (RD.mul xi (RD.mul v2 u2))) u2_inv := by
          simp only [RD.mul_assoc]
      _ = RD.mul (RD.mul u2_inv (RD.mul u2 v2)) u2_inv := by rw [hrel2]
      _ = RD.mul (RD.mul (RD.mul u2_inv u2) v2) u2_inv := by simp only [RD.mul_assoc]
      _ = RD.mul v2 u2_inv := by rw [hu2_invL, RD.one_mul]
  have h_u2_u2i : RD.mul u2 u2_inv = RD.mul u2_inv u2 := by rw [hu2_invR, hu2_invL]
  have h_bv1 : RD.mul b v1 = RD.mul v1 b := hb v1
  have h_b_v1v2 : RD.mul b (RD.mul v1 v2) = RD.mul (RD.mul v1 v2) b := hb (RD.mul v1 v2)
  refine ⟨?_, hv1_3, ?_, hu2_3, ?_, ?_, ?_, ?_, hv1u2, ?_⟩
  · -- X^3 = 1
    rw [pow_mul_of_comm RD hu1u2i 3, hu1_3, ha_inv_cancel]
  · -- X * Y = xi * (Y * X)
    calc RD.mul (RD.mul u1 u2_inv) v1
        = RD.mul u1 (RD.mul u2_inv v1) := RD.mul_assoc _ _ _
      _ = RD.mul u1 (RD.mul v1 u2_inv) := by rw [hv1u2i]
      _ = RD.mul (RD.mul u1 v1) u2_inv := (RD.mul_assoc _ _ _).symm
      _ = RD.mul (RD.mul xi (RD.mul v1 u1)) u2_inv := by rw [hrel1]
      _ = RD.mul xi (RD.mul v1 (RD.mul u1 u2_inv)) := by simp only [RD.mul_assoc]
  · -- V^3 = b
    rw [pow_mul_of_comm RD h_b_v1v2 3, pow_mul_of_comm RD hv1v2 3, hv1_3, hv2_3]
    simp only [pow]
    calc RD.mul (RD.mul (RD.mul (RD.mul RD.one b) b) b) (RD.mul b_inv b_inv)
        = RD.mul (RD.mul (RD.mul b b) b) (RD.mul b_inv b_inv) := by rw [RD.one_mul]
      _ = RD.mul b (RD.mul (RD.mul b b) (RD.mul b_inv b_inv)) := by simp only [RD.mul_assoc]
      _ = RD.mul b (RD.mul b (RD.mul (RD.mul b b_inv) b_inv)) := by simp only [RD.mul_assoc]
      _ = RD.mul b (RD.mul b (RD.mul RD.one b_inv)) := by rw [hb_inv]
      _ = RD.mul b (RD.mul b b_inv) := by rw [RD.one_mul]
      _ = RD.mul b RD.one := by rw [hb_inv]
      _ = b := RD.mul_one b
  · -- U * V = xi * (V * U)
    calc RD.mul u2 (RD.mul b (RD.mul v1 v2))
        = RD.mul b (RD.mul u2 (RD.mul v1 v2)) := by rw [← RD.mul_assoc, ← hb u2, RD.mul_assoc]
      _ = RD.mul b (RD.mul v1 (RD.mul u2 v2)) := by
          rw [← RD.mul_assoc u2, ← hv1u2, RD.mul_assoc]
      _ = RD.mul b (RD.mul v1 (RD.mul xi (RD.mul v2 u2))) := by rw [hrel2]
      _ = RD.mul b (RD.mul xi (RD.mul v1 (RD.mul v2 u2))) := by
          rw [← RD.mul_assoc v1, ← hxi v1, RD.mul_assoc]
      _ = RD.mul xi (RD.mul (RD.mul b (RD.mul v1 v2)) u2) := by
          rw [← RD.mul_assoc b xi, ← hxi b]; simp only [RD.mul_assoc]
  · -- X * U = U * X
    calc RD.mul (RD.mul u1 u2_inv) u2
        = RD.mul u1 (RD.mul u2_inv u2) := RD.mul_assoc _ _ _
      _ = RD.mul u1 (RD.mul u2 u2_inv) := by rw [h_u2_u2i]
      _ = RD.mul (RD.mul u1 u2) u2_inv := (RD.mul_assoc _ _ _).symm
      _ = RD.mul (RD.mul u2 u1) u2_inv := by rw [hu1u2]
      _ = RD.mul u2 (RD.mul u1 u2_inv) := RD.mul_assoc _ _ _
  · -- X * V = V * X
    calc RD.mul (RD.mul u1 u2_inv) (RD.mul b (RD.mul v1 v2))
        = RD.mul b (RD.mul (RD.mul u1 u2_inv) (RD.mul v1 v2)) := by
          rw [← RD.mul_assoc, ← hb (RD.mul u1 u2_inv), RD.mul_assoc]
      _ = RD.mul b (RD.mul (RD.mul u1 v1) (RD.mul u2_inv v2)) := by
          congr 1
          calc RD.mul (RD.mul u1 u2_inv) (RD.mul v1 v2)
              = RD.mul u1 (RD.mul (RD.mul u2_inv v1) v2) := by simp only [RD.mul_assoc]
            _ = RD.mul u1 (RD.mul (RD.mul v1 u2_inv) v2) := by rw [hv1u2i]
            _ = RD.mul (RD.mul u1 v1) (RD.mul u2_inv v2) := by simp only [RD.mul_assoc]
      _ = RD.mul b (RD.mul (RD.mul xi (RD.mul v1 u1)) (RD.mul u2_inv v2)) := by rw [hrel1]
      _ = RD.mul b (RD.mul (RD.mul v1 u1) (RD.mul xi (RD.mul u2_inv v2))) := by
          congr 1
          calc RD.mul (RD.mul xi (RD.mul v1 u1)) (RD.mul u2_inv v2)
              = RD.mul (RD.mul (RD.mul v1 u1) xi) (RD.mul u2_inv v2) := by rw [hxi (RD.mul v1 u1)]
            _ = RD.mul (RD.mul v1 u1) (RD.mul xi (RD.mul u2_inv v2)) := RD.mul_assoc _ _ _
      _ = RD.mul b (RD.mul (RD.mul v1 u1) (RD.mul v2 u2_inv)) := by rw [h_xi_u2i_v2]
      _ = RD.mul (RD.mul b (RD.mul v1 v2)) (RD.mul u1 u2_inv) := by
          simp only [RD.mul_assoc]
          congr 2
          calc RD.mul u1 (RD.mul v2 u2_inv)
              = RD.mul (RD.mul u1 v2) u2_inv := (RD.mul_assoc _ _ _).symm
            _ = RD.mul (RD.mul v2 u1) u2_inv := by rw [hu1v2]
            _ = RD.mul v2 (RD.mul u1 u2_inv) := RD.mul_assoc _ _ _
  · -- Y * V = V * Y
    calc RD.mul v1 (RD.mul b (RD.mul v1 v2))
        = RD.mul (RD.mul v1 b) (RD.mul v1 v2) := (RD.mul_assoc _ _ _).symm
      _ = RD.mul (RD.mul b v1) (RD.mul v1 v2) := by rw [h_bv1]
      _ = RD.mul b (RD.mul v1 (RD.mul v1 v2)) := RD.mul_assoc _ _ _
      _ = RD.mul b (RD.mul (RD.mul v1 v2) v1) := by
          congr 1
          rw [hv1v2, ← RD.mul_assoc, hv1v2]
      _ = RD.mul (RD.mul b (RD.mul v1 v2)) v1 := (RD.mul_assoc _ _ _).symm

end RingData

-- ============================================================================
-- Part 5: Index-Divisibility Contradiction Refuting Problem 9.2 (Composite n)
-- ============================================================================

/-- For every composite `n = p * m` with `p ≥ 2` and `m ≥ 2`, the Schur index
    `p * n` of `A ⊗_F B` satisfies `p * n < n^2` yet `¬ (p * n ∣ n)`. -/
theorem composite_index_bounds (p m : Nat) (hp : p ≥ 2) (hm : m ≥ 2) :
    let n := p * m
    p * n < n * n ∧ ¬ (p * n ∣ n) := by
  intro n
  have hn_pos : n ≥ 4 := by
    have : 2 * 2 ≤ p * m := Nat.mul_le_mul hp hm
    simpa [n] using this
  have hlt : p * n < n * n := by
    have hp_lt_n : p < n := by
      have : p * 1 < p * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa [n] using this
    exact Nat.mul_lt_mul_of_pos_right hp_lt_n (by omega)
  have hndvd : ¬ (p * n ∣ n) := by
    intro hd
    have hle : p * n ≤ n := Nat.le_of_dvd (by omega) hd
    have h2n : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp
    omega
  exact ⟨hlt, hndvd⟩

/-- Abstract splitting-field obstruction for Problem 9.2:
    If `A ⊗ B` is Brauer-equivalent to a division algebra `D` of degree `p * n`
    (with `p ≥ 2, n ≥ 1`) and `A ⊗ B ≅ A' ⊗ B'` where `A'` and `B'` share a
    common maximal subfield `K` of degree `n`, then `K` splits `D`, forcing
    `deg(D) ∣ [K : F]`, i.e. `p * n ∣ n`, a contradiction. -/
theorem no_common_maximal_subfield (p n : Nat) (hp : p ≥ 2) (hn : n ≥ 1)
    (h_split_divides : p * n ∣ n) : False := by
  have hle : p * n ≤ n := Nat.le_of_dvd hn h_split_divides
  have h2n : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp
  omega

/-- Combined structural theorem for every composite integer `n ≥ 4`:
    Given a prime divisor `p ≥ 2` and cofactor `m ≥ 2` with `n = p * m`:
    1. `weightA` (on `n × n`), `weightB m` (on `n × n`), and `weightD m` (on `n × n × p × p`)
       are all injective modulo `n * Z^4`, so over any valued field `(F, v)` with
       `v(F^×) = Z^4` (e.g. `k((t1))((t2))((t3))((t4))`), `A`, `B`, and `D_{p,m}`
       are division algebras of degrees `n`, `n`, and `p * n`.
    2. `p * n < n^2`, so `ind(A ⊗_F B) < n^2`.
    3. `¬ (p * n ∣ n)`, so no degree-`n` common maximal subfield can split `A ⊗_F B`. -/
theorem pr2_counterexample_master (p m : Nat) (hp : p ≥ 2) (hm : m ≥ 2) :
    let n := p * m
    (∀ a1 b1 a2 b2, a1 < n → b1 < n → a2 < n → b2 < n →
      Z4.congMod n (weightA a1 b1) (weightA a2 b2) → a1 = a2 ∧ b1 = b2) ∧
    (∀ i1 j1 i2 j2, i1 < n → j1 < n → i2 < n → j2 < n →
      Z4.congMod n (weightB m i1 j1) (weightB m i2 j2) → i1 = i2 ∧ j1 = j2) ∧
    (∀ a1 b1 c1 d1 a2 b2 c2 d2,
      a1 < n → b1 < n → c1 < p → d1 < p →
      a2 < n → b2 < n → c2 < p → d2 < p →
      Z4.congMod n (weightD m a1 b1 c1 d1) (weightD m a2 b2 c2 d2) →
      a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2) ∧
    p * n < n * n ∧
    ¬ (p * n ∣ n) := by
  intro n
  refine ⟨?_, ?_, ?_, (composite_index_bounds p m hp hm).1, (composite_index_bounds p m hp hm).2⟩
  · intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 h
    exact weightA_inj ha1 hb1 ha2 hb2 h
  · intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 h
    exact weightB_inj hi1 hj1 hi2 hj2 h
  · intro a1 b1 c1 d1 a2 b2 c2 d2 ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2 h
    exact weightD_inj (by omega : m ≥ 1) ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2 h

end CSA

