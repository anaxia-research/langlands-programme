import Mathlib

/-!
# Alternating forms live in even dimension

A skew-symmetric invertible matrix over a field in which `2 ≠ 0` has even size.  In the
decomposition of a polarised module this shows that a summand whose sign is opposite to the
sign of the module occurs with even multiplicity: its multiplicity space carries a
nondegenerate alternating form.
-/

namespace LanglandsProgramme

theorem even_of_skew {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) K) (hskew : Q.transpose = -Q) (hdet : Q.det ≠ 0) : Even n := by
  have h := congrArg Matrix.det hskew
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h
  have h3 : (2 : K) * Q.det = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h2 h4
  · exact hdet h4

end LanglandsProgramme
