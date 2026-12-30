import Mathlib

/-!
# Parity bookkeeping for Arthur parameters

The representation `Sym^{b-1}` of `SL₂` has weights `(b-1)/2 - i`, `0 ≤ i < b`.  We work with
the doubled weights `b - 1 - 2 i`.  They are stable under negation, which is realised by the
involution `i ↦ b - 1 - i`; the weight `0` occurs exactly when `b` is odd, and then only once;
for `b` even the involution has no fixed point.  So in a summand `μ ⊠ S_b` of a parameter the
pieces pair off into hyperbolic pairs, except one middle piece when `b` is odd, and the
dimension `∑ mⱼ bⱼ` splits as twice the hyperbolic part plus `∑_{bⱼ odd} mⱼ`.
-/

namespace LanglandsProgramme

/-- The doubled weight `b - 1 - 2 i` of `Sym^{b-1}`, as an integer. -/
def dweight (b i : ℕ) : ℤ := (b : ℤ) - 1 - 2 * i

/-- Negation of weights is realised by `i ↦ b - 1 - i`. -/
theorem dweight_neg (b i : ℕ) (hi : i < b) : dweight b (b - 1 - i) = - dweight b i := by
  unfold dweight
  have h1 : (((b - 1 - i : ℕ)) : ℤ) = (b : ℤ) - 1 - i := by omega
  rw [h1]
  ring

/-- The weight `0` occurs exactly when `b` is odd. -/
theorem exists_zero_weight_iff (b : ℕ) : (∃ i, i < b ∧ dweight b i = 0) ↔ Odd b := by
  constructor
  · rintro ⟨i, _, h⟩
    unfold dweight at h
    exact ⟨i, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by omega, by unfold dweight; push_cast; ring⟩

/-- The zero weight, when it occurs, occurs once. -/
theorem zero_weight_unique (b i j : ℕ) (hi : dweight b i = 0) (hj : dweight b j = 0) : i = j := by
  unfold dweight at hi hj
  omega

/-- The involution `i ↦ b - 1 - i` has a fixed point in `[0, b)` exactly when `b` is odd. -/
theorem fixed_point_iff (b : ℕ) : (∃ i, i < b ∧ b - 1 - i = i) ↔ Odd b := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by omega, by omega⟩

/-- For `b` even the involution has no fixed point, so all pieces pair off. -/
theorem no_fixed_point_of_even (b : ℕ) (hb : Even b) (i : ℕ) (hi : i < b) : b - 1 - i ≠ i := by
  intro h
  have : Odd b := (fixed_point_iff b).mp ⟨i, hi, h⟩
  exact (Nat.not_even_iff_odd.mpr this) hb

/-- The dimension count: `∑ mⱼ bⱼ = 2 ∑ mⱼ ⌊bⱼ/2⌋ + ∑ mⱼ (bⱼ mod 2)`. -/
theorem dim_split {ι : Type*} (s : Finset ι) (m b : ι → ℕ) :
    ∑ j ∈ s, m j * b j = 2 * ∑ j ∈ s, m j * (b j / 2) + ∑ j ∈ s, m j * (b j % 2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := Nat.div_add_mod (b j) 2
  calc m j * b j = m j * (2 * (b j / 2) + b j % 2) := by rw [h]
    _ = 2 * (m j * (b j / 2)) + m j * (b j % 2) := by ring

end LanglandsProgramme
