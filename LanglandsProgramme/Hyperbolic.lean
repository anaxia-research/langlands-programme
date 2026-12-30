import Mathlib

/-!
# Hyperbolic modules

On `W × W^∨` the form `B((w,f),(w',f')) = f'(w) + ε f(w')` is nondegenerate, `ε`-symmetric
when `ε² = 1`, and invariant under `w ↦ T w`, `f ↦ f ∘ T⁻¹` for every linear automorphism `T`
of `W`; hence it is invariant under every representation of a group on `W` acting on `W × W^∨`
by the representation and its contragredient.
-/

namespace LanglandsProgramme

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The hyperbolic form of sign `ε` on `W × Module.Dual K W`. -/
def hyp (ε : K) : (W × Module.Dual K W) →ₗ[K] (W × Module.Dual K W) →ₗ[K] K :=
  LinearMap.mk₂ K (fun p q => q.2 p.1 + ε * p.2 q.1)
    (by intro p p' q; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (by intro c p q; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          smul_eq_mul]; ring)
    (by intro p q q'; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (by intro c p q; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          smul_eq_mul]; ring)

@[simp] theorem hyp_apply (ε : K) (p q : W × Module.Dual K W) :
    hyp ε p q = q.2 p.1 + ε * p.2 q.1 := rfl

/-- `ε`-symmetry of the hyperbolic form. -/
theorem hyp_epsSymm (ε : K) (hε : ε * ε = 1) (p q : W × Module.Dual K W) :
    hyp ε q p = ε * hyp ε p q := by
  simp only [hyp_apply]
  linear_combination (-(p.2 q.1)) * hε

/-- Nondegeneracy of the hyperbolic form. -/
theorem hyp_nondegenerate (ε : K) (hε : ε ≠ 0) (p : W × Module.Dual K W)
    (hp : ∀ q, hyp ε p q = 0) : p = 0 := by
  obtain ⟨w, f⟩ := p
  have hw : w = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff K w).mp
    intro g
    simpa using hp (0, g)
  have hf : f = 0 := by
    apply LinearMap.ext
    intro w'
    have := hp (w', 0)
    simp only [hyp_apply, LinearMap.zero_apply, zero_add] at this
    simpa [hε] using this
  simp [hw, hf]

/-- Invariance of the hyperbolic form under a linear automorphism and its contragredient. -/
theorem hyp_invariant (ε : K) (T : W ≃ₗ[K] W) (p q : W × Module.Dual K W) :
    hyp ε (T p.1, p.2.comp T.symm.toLinearMap) (T q.1, q.2.comp T.symm.toLinearMap)
      = hyp ε p q := by
  simp

/-- Invariance under a group representation. -/
theorem hyp_invariant_rep {G : Type*} [Group G] (ε : K) (ρ : G →* (W ≃ₗ[K] W)) (g : G)
    (p q : W × Module.Dual K W) :
    hyp ε (ρ g p.1, p.2.comp (ρ g).symm.toLinearMap) (ρ g q.1, q.2.comp (ρ g).symm.toLinearMap)
      = hyp ε p q :=
  hyp_invariant ε (ρ g) p q

end LanglandsProgramme
