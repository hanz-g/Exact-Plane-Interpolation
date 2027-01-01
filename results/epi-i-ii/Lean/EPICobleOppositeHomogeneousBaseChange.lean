import EPICobleOppositeHomogeneousRuling

/-! Scalar extension of the exact homogeneous ruling substitution.
This uses one same array of two linear forms, with no new choice of
coefficients after passing from K(z) to completed Laurent scalars. -/
noncomputable section
namespace EPI.CobleOppositeRuling
open MvPolynomial
set_option autoImplicit false
universe u v
variable {F : Type u} {L : Type v} [Field F] [Field L]

theorem rulingRows_map (φ : F →+* L) (a b c d : F) (j : Fin 2) :
    MvPolynomial.map φ (rulingRows a b c d j) =
      rulingRows (φ a) (φ b) (φ c) (φ d) j := by
  fin_cases j
  · change MvPolynomial.map φ (C a * X 0 + C b * X 1) =
      C (φ a)*X 0 + C (φ b)*X 1
    simp only [map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X]
  · change MvPolynomial.map φ (C c * X 0 + C d * X 1) =
      C (φ c)*X 0 + C (φ d)*X 1
    simp only [map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X]

theorem literal_ruling_change_scalar_extension (φ : F →+* L) (a b c d s : F)
    (p : MvPolynomial (Fin 2) F) :
    MvPolynomial.map φ (C s * aeval (rulingRows a b c d) p) =
      C (φ s) * aeval (rulingRows (φ a) (φ b) (φ c) (φ d)) (MvPolynomial.map φ p) := by
  have hc : (algebraMap L (MvPolynomial (Fin 2) L)).comp φ =
      (MvPolynomial.map φ).comp (algebraMap F (MvPolynomial (Fin 2) F)) := by
    apply RingHom.ext
    intro r
    change C (φ r) = MvPolynomial.map φ (C r)
    exact (MvPolynomial.map_C φ r).symm
  rw [map_mul,MvPolynomial.map_C, MvPolynomial.map_aeval_eq_aeval_map φ (MvPolynomial.map φ) hc]
  exact congrArg (fun f : Fin 2 → MvPolynomial (Fin 2) L =>
    C (φ s) * aeval f (MvPolynomial.map φ p)) (funext (rulingRows_map φ a b c d))

theorem homogeneousOppositeTransform_scalar_extension (φ : F →+* L) (h : ℕ) (z a b s : F)
    (hD : oppositeDet z a b ≠ 0) (hs : s ≠ 0) (p : BinaryForm F h) :
    MvPolynomial.map φ (homogeneousOppositeTransform h z a b s hD hs p).val =
      C (φ s) * aeval (rulingRows (φ a) (φ b) (φ z * φ b) (φ a)) (MvPolynomial.map φ p.val) := by
  rw [homogeneousOppositeTransform_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact (literal_ruling_change_scalar_extension φ a b (z*b) a s p.val).trans
    (congrArg (fun c : L =>
      C (φ s) * aeval (rulingRows (φ a) (φ b) c (φ a)) (MvPolynomial.map φ p.val))
      (map_mul φ z b))

end EPI.CobleOppositeRuling
