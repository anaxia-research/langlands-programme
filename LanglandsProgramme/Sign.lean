import Mathlib

/-!
# Uniqueness of the sign of an invariant form

If a nonzero bilinear form is `ε`-symmetric and a nonzero multiple of it is `ε'`-symmetric,
then `ε = ε'`.  This is the step of the sign lemma for conjugate self-dual irreducible modules
which shows that the sign does not depend on the chosen invariant form.
-/

namespace LanglandsProgramme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `B` is `ε`-symmetric: `B y x = ε * B x y` for all `x y`. -/
def IsEpsSymm (B : V →ₗ[K] V →ₗ[K] K) (ε : K) : Prop :=
  ∀ x y, B y x = ε * B x y

theorem exists_ne_zero_of_ne_zero (B : V →ₗ[K] V →ₗ[K] K) (hB : B ≠ 0) :
    ∃ x y, B x y ≠ 0 := by
  by_contra hne
  push Not at hne
  apply hB
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp [hne x y]

/-- The sign of an invariant form is unchanged by rescaling. -/
theorem sign_unique (B : V →ₗ[K] V →ₗ[K] K) (hB : B ≠ 0) (ε ε' c : K) (hc : c ≠ 0)
    (h : IsEpsSymm B ε) (h' : IsEpsSymm (c • B) ε') : ε = ε' := by
  obtain ⟨x, y, hxy⟩ := exists_ne_zero_of_ne_zero B hB
  have h1 := h x y
  have h2 := h' x y
  simp only [LinearMap.smul_apply, smul_eq_mul] at h2
  rw [h1] at h2
  have h3 : (ε - ε') * (c * B x y) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact sub_eq_zero.mp h4
  · exact absurd h4 (mul_ne_zero hc hxy)

/-- A nonzero form cannot be both `1`-symmetric and `-1`-symmetric when `2 ≠ 0`. -/
theorem not_symm_and_alt (B : V →ₗ[K] V →ₗ[K] K) (hB : B ≠ 0) (h2 : (2 : K) ≠ 0)
    (hs : IsEpsSymm B 1) (ha : IsEpsSymm B (-1)) : False := by
  have := sign_unique B hB 1 (-1) 1 one_ne_zero hs (by simpa using ha)
  apply h2
  linear_combination this

end LanglandsProgramme
