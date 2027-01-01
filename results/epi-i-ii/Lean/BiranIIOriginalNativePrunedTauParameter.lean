import BiranIIOriginalNativePrunedAffineRatioMap

/-! Both canonical descriptions of the native pruned τ-chart have
the same coefficient arrow, including every polynomial in τ. -/
namespace BiranII.OriginalNativePrunedTauParameter
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedAffineRatioMap
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (J : Ideal (Polynomial A)) (d : A)
local notation "T" => (Polynomial.X : Polynomial A)
local notation "H" => J.affineBlowup T (Localization.Away T)
local notation "N" => Localization.Away (algebraMap (Polynomial A) H (Polynomial.C d))
local notation "W" hx:arg => HomogeneousLocalization.Away (grade J) (monomialDegreeOne hx)

omit [Field k] [Algebra k A] in
theorem actual_pruned_original_tau_open_coeff (hx : T ∈ J) :
    ((algebraMap H N).comp
      (awayEquivAffineBlowup (Localization.Away T) hx).toAlgHom.toRingHom).comp
        (algebraMap (Polynomial A) (W hx)) =
    (algebraMap H N).comp (algebraMap (Polynomial A) H) := by
  let E : W hx ≃ₐ[Polynomial A] H := awayEquivAffineBlowup (Localization.Away T) hx
  let fromOld : W hx →+* H := E.toRingEquiv.toRingHom
  let toOpen : H →+* N := algebraMap H N
  apply RingHom.ext
  intro b
  change toOpen (E (algebraMap (Polynomial A) (W hx) b)) =
    toOpen (algebraMap (Polynomial A) H b)
  apply congrArg toOpen
  have hOne : E (1 : W hx) = (1 : H) := map_one fromOld
  have hSmul : E (b • (1 : W hx)) = b • E (1 : W hx) :=
    @AlgEquiv.map_smul' (Polynomial A) (W hx) H _ _ _ _ _ _ E b (1 : W hx)
  simpa only [Algebra.algebraMap_eq_smul_one] using
    hSmul.trans (congrArg (fun z : H => b • z) hOne)

variable (coord : AxisPolynomial k →ₐ[k] A)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
variable [Algebra (AxisPolynomial k) (Localization.Away d)]
variable (hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)

include hD in
theorem actual_native_tau_ratio_ring_parameter :
    (nativeTensorRatioCoeff J d coord ha).comp
      (MvPolynomial.C : Polynomial k →+* RelativeRatios k) =
    ((algebraMap H N).comp (algebraMap (Polynomial A) H)).comp
      (Polynomial.mapRingHom (algebraMap k A)) := by
  have he : originalNativePrunedAffineRatioMap J d coord ha hD =
      nativeTensorRatioCoeff J d coord ha :=
    RingHom.ext (native_tensor_to_pruned_affine_left J d coord ha hD)
  exact (congrArg (fun f : RelativeRatios k →+* N => f.comp MvPolynomial.C) he).symm.trans
    (native_pruned_affine_ratio_preserves_parameter_ring J d coord ha hD)

end
end BiranII.OriginalNativePrunedTauParameter
