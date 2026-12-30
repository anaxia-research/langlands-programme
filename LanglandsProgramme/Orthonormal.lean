import Mathlib

/-!
# Orthonormal bases and hyperbolic pairs

Over an algebraically closed field in which `2` is invertible, a nondegenerate symmetric
bilinear form on a finite-dimensional space has an orthonormal basis, and two orthonormal
vectors give a hyperbolic pair.  In the decomposition theorem this is the step that splits the
multiplicity space of a summand of the right sign into `⌊m/2⌋` hyperbolic planes and an
anisotropic part of dimension `m - 2⌊m/2⌋`.
-/

namespace LanglandsProgramme

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On a basis that is orthogonal for a nondegenerate form, the diagonal entries are nonzero. -/
theorem diag_ne_zero_of_orthogonal {ι : Type*} (B : LinearMap.BilinForm K V)
    (hN : B.Nondegenerate) (v : Basis ι K V) (hv : ∀ i j, i ≠ j → B (v i) (v j) = 0) (i : ι) :
    B (v i) (v i) ≠ 0 := by
  intro h0
  have hzero : B (v i) = 0 := by
    apply v.ext
    intro j
    by_cases hij : i = j
    · subst hij; simpa using h0
    · simpa using hv i j hij
  exact v.ne_zero i (hN.1 (v i) (fun n => by rw [hzero]; rfl))

section Orthonormal

variable [IsAlgClosed K] [Invertible (2 : K)] [FiniteDimensional K V]

/-- A nondegenerate symmetric form over an algebraically closed field has an orthonormal basis. -/
theorem exists_orthonormal_basis (B : LinearMap.BilinForm K V) (hS : ∀ x y, B x y = B y x)
    (hN : B.Nondegenerate) :
    ∃ v : Basis (Fin (finrank K V)) K V, ∀ i j, B (v i) (v j) = if i = j then 1 else 0 := by
  have hS' : LinearMap.IsSymm B :=
    LinearMap.BilinForm.isSymm_iff.mp (LinearMap.BilinForm.isSymm_def.mpr hS)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hS'
  have hv' : ∀ i j, i ≠ j → B (v i) (v j) = 0 := fun i j hij => hv hij
  have hne := diag_ne_zero_of_orthogonal B hN v hv'
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (B (v i) (v i)) two_pos
  have hs0 : ∀ i, s i ≠ 0 := by
    intro i h
    apply hne i
    rw [← hs i, h]
    simp
  let u : Fin (finrank K V) → Kˣ := fun i => Units.mk0 (s i)⁻¹ (inv_ne_zero (hs0 i))
  refine ⟨v.unitsSMul u, ?_⟩
  intro i j
  simp only [Basis.unitsSMul_apply, Units.smul_def, u, Units.val_mk0, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [← hs i]
    field_simp [hs0 i]
  · rw [hv' i j hij]
    simp

end Orthonormal

/-- Two orthonormal vectors span a hyperbolic plane: with `t ^ 2 = -1`, the vectors
`e₁ + t e₂` and `(e₁ - t e₂)/2` are isotropic and pair to `1`. -/
theorem hyperbolic_pair_of_orthonormal (B : LinearMap.BilinForm K V) (e₁ e₂ : V)
    (h11 : B e₁ e₁ = 1) (h22 : B e₂ e₂ = 1) (h12 : B e₁ e₂ = 0) (h21 : B e₂ e₁ = 0)
    [Invertible (2 : K)] (t : K) (ht : t ^ 2 = -1) :
    B (e₁ + t • e₂) (e₁ + t • e₂) = 0 ∧
    B ((2 : K)⁻¹ • (e₁ - t • e₂)) ((2 : K)⁻¹ • (e₁ - t • e₂)) = 0 ∧
    B (e₁ + t • e₂) ((2 : K)⁻¹ • (e₁ - t • e₂)) = 1 := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h22, h12, h21]
    linear_combination ht
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, h22, h12, h21]
    linear_combination (2 : K)⁻¹ * (2 : K)⁻¹ * ht
  · simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, h11, h22, h12, h21]
    field_simp
    linear_combination -ht

/-- The dimension count of the Witt decomposition of the multiplicity space. -/
theorem witt_count (m : ℕ) : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm

end LanglandsProgramme
