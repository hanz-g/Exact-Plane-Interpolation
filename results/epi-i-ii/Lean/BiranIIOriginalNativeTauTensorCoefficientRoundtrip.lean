import BiranIIOriginalNativeTauTensorReverse

/-! Small coefficient equalities for both actual inverse directions. -/
namespace BiranII.OriginalNativeTauTensorCoefficientRoundtrip
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

local instance (k : Type u) [Field k] :
    Algebra (AxisPolynomial k) (RelativeRatios k) := (scaledAxisMap k).toAlgebra

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (J : Ideal (Polynomial A)) (d : A) (coord : AxisPolynomial k →ₐ[k] A)
local notation "P" => AxisPolynomial k
local notation "Q" => RelativeRatios k
local notation "T" => (Polynomial.X : Polynomial A)
local notation "H" => Ideal.affineBlowup J T (Localization.Away T)
local notation "N" => Localization.Away (algebraMap (Polynomial A) H (Polynomial.C d))
local notation "D" => Localization.Away d
local notation "j" => (algebraMap H N)
local notation "i" => (algebraMap (Polynomial A) H)

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]
variable (ha : ∀ axisIdx : Fin 2, Polynomial.C (coord (MvPolynomial.X axisIdx)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)

local notation "l" => (tauTensorLeft (k := k) d)
local notation "r" => (tauTensorRight (k := k) d)
local notation "E" => Q ⊗[P] D
local notation "u" => (nativeTauTensorCoeff (k := k) d)
local notation "rev" => (nativeTensorToPrunedAffine J d coord ha hD)
local notation "pC" => (Polynomial.mapRingHom (algebraMap k A))

theorem native_reverse_preserves_all_old_coefficients :
    (rev).comp u = (j).comp i := by
  let f : E →+* N := rev
  apply Polynomial.ringHom_ext
  · intro a
    change f (u (Polynomial.C a)) = j (i (Polynomial.C a))
    exact (congrArg f (native_tau_tensor_coeff_C (k := k) d a)).trans
      ((native_tensor_to_pruned_affine_right J d coord ha hD _).trans
        (native_pruned_localized_coeff_read J d a))
  · change f (u T) = j (i T)
    exact (congrArg f (native_tau_tensor_coeff_X (k := k) d)).trans
      ((native_tensor_to_pruned_affine_left J d coord ha hD _).trans
        (native_tensor_ratio_coeff_parameter J d coord ha))

include hD in
theorem native_forward_coefficient_preserves_all_parameter :
    (u).comp pC = (l).comp MvPolynomial.C := by
  apply Polynomial.ringHom_ext
  · intro a
    change u (Polynomial.map (algebraMap k A) (Polynomial.C a)) =
      l (MvPolynomial.C (Polynomial.C a))
    have hD₁ : algebraMap P D (MvPolynomial.C a) = algebraMap A D (algebraMap k A a) :=
      (RingHom.congr_fun hD _).trans (congrArg (algebraMap A D) (coord.commutes a))
    have hb : (l).comp (algebraMap P Q) = (r).comp (algebraMap P D) :=
      Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
    have hb₁ := (RingHom.congr_fun hb (MvPolynomial.C a)).symm
    change r (algebraMap P D (MvPolynomial.C a)) = l (scaledAxisMap k (MvPolynomial.C a)) at hb₁
    rw [Polynomial.map_C]
    exact (native_tau_tensor_coeff_C (k := k) d _).trans
      ((congrArg r hD₁.symm).trans (hb₁.trans
        (congrArg l (MvPolynomial.eval₂Hom_C _ _ _))))
  · change u (Polynomial.map (algebraMap k A) (Polynomial.X : Polynomial k)) =
      l (MvPolynomial.C (Polynomial.X : Polynomial k))
    rw [Polynomial.map_X]
    exact native_tau_tensor_coeff_X (k := k) d

end
end BiranII.OriginalNativeTauTensorCoefficientRoundtrip
