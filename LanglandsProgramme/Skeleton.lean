import Mathlib

/-!
# The logical structure of the main theorem

Automorphic representations, Galois parameters, standard Satake data and infinitesimal
characters are abstract types and functions.  The construction of Galois parameters, the
composition with an L-homomorphism and the descent from Galois parameters to automorphic
representations are recorded as named hypotheses; the cited theorems on `GL_n` and the
endoscopic classification enter only through them.  From these hypotheses we derive the
existence of a weak lift for every L-algebraic automorphic representation, and the
automorphy of every semisimple geometric parameter.
-/

namespace LanglandsProgramme

/-- The data of the main theorem for a source group `G` and a target group `H`. -/
structure FunctorialitySetting where
  /-- Places of the number field. -/
  Place : Type*
  /-- Automorphic representations of `G(𝔸)` and of `H(𝔸)`. -/
  AutG : Type*
  AutH : Type*
  /-- L-parameters valued in `ᴸG` and `ᴸH`. -/
  ParG : Type*
  ParH : Type*
  /-- Standard Satake data and infinitesimal characters for `G` and `H`. -/
  SatG : Type*
  SatH : Type*
  InfG : Type*
  InfH : Type*
  /-- L-algebraicity. -/
  LalgG : AutG → Prop
  LalgH : AutH → Prop
  /-- Semisimple geometric parameters. -/
  GeomG : ParG → Prop
  GeomH : ParH → Prop
  /-- Satake data and infinitesimal characters of automorphic representations. -/
  satG : AutG → Place → SatG
  satH : AutH → Place → SatH
  infG : AutG → InfG
  infH : AutH → InfH
  /-- Standard data of Frobenius elements and Hodge–Tate data of parameters. -/
  frobG : ParG → Place → SatG
  frobH : ParH → Place → SatH
  htG : ParG → InfG
  htH : ParH → InfH
  /-- The L-homomorphism `r` on parameters, Satake data and infinitesimal characters. -/
  rPar : ParG → ParH
  rSat : SatG → SatH
  rInf : InfG → InfH

namespace FunctorialitySetting

variable (S : FunctorialitySetting)

/-- `σ` is a weak lift of `π`: Satake data match under `r` at almost all places, and the
infinitesimal character of `σ` is the image of that of `π`. -/
def IsWeakLift (π : S.AutG) (σ : S.AutH) : Prop :=
  (∀ᶠ v in Filter.cofinite, S.satH σ v = S.rSat (S.satG π v)) ∧ S.infH σ = S.rInf (S.infG π)

/-- Galois parameters of L-algebraic representations (the construction theorem). -/
def Construction : Prop :=
  ∀ π, S.LalgG π → ∃ φ, S.GeomG φ ∧ (∀ᶠ v in Filter.cofinite, S.frobG φ v = S.satG π v) ∧
    S.htG φ = S.infG π

/-- Composition with `r` preserves semisimple geometric parameters and transports
Frobenius data and Hodge–Tate data. -/
def Composition : Prop :=
  ∀ φ, S.GeomG φ → S.GeomH (S.rPar φ) ∧
    (∀ᶠ v in Filter.cofinite, S.frobH (S.rPar φ) v = S.rSat (S.frobG φ v)) ∧
    S.htH (S.rPar φ) = S.rInf (S.htG φ)

/-- Descent: every semisimple geometric parameter of `H` is attached to an L-algebraic
automorphic representation. -/
def Descent : Prop :=
  ∀ ψ, S.GeomH ψ → ∃ σ, S.LalgH σ ∧ (∀ᶠ v in Filter.cofinite, S.satH σ v = S.frobH ψ v) ∧
    S.infH σ = S.htH ψ

/-- The main theorem: every L-algebraic automorphic representation of `G` has an
L-algebraic weak lift to `H`. -/
theorem exists_weak_lift (hC : S.Construction) (hR : S.Composition) (hD : S.Descent)
    (π : S.AutG) (hπ : S.LalgG π) : ∃ σ, S.LalgH σ ∧ S.IsWeakLift π σ := by
  obtain ⟨φ, hφ, hfrob, hht⟩ := hC π hπ
  obtain ⟨hgeom, hfrobR, hhtR⟩ := hR φ hφ
  obtain ⟨σ, hσ, hsat, hinf⟩ := hD (S.rPar φ) hgeom
  refine ⟨σ, hσ, ?_, ?_⟩
  · filter_upwards [hsat, hfrobR, hfrob] with v h1 h2 h3
    rw [h1, h2, h3]
  · rw [hinf, hhtR, hht]

/-- The converse direction of the corollary on Galois parameters: every semisimple
geometric parameter of `H` comes from an L-algebraic automorphic representation. -/
theorem parameter_is_automorphic (hD : S.Descent) (ψ : S.ParH) (hψ : S.GeomH ψ) :
    ∃ σ, S.LalgH σ ∧ (∀ᶠ v in Filter.cofinite, S.satH σ v = S.frobH ψ v) ∧
      S.infH σ = S.htH ψ :=
  hD ψ hψ

end FunctorialitySetting

end LanglandsProgramme
