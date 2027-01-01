import BiranIIOriginalNativeTauTensorReverse

/-! The actual ratio map on the pruned τ chart preserves the whole original
parameter ring k[T], independently of the inverse proofs. -/
namespace BiranII.OriginalNativePrunedAffineRatioMap
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

local instance (k : Type u) [Field k] :
    Algebra (AxisPolynomial k) (RelativeRatios k) := (scaledAxisMap k).toAlgebra

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (J : Ideal (Polynomial A)) (d : A) (coord : AxisPolynomial k →ₐ[k] A)
local notation "Q" => RelativeRatios k
local notation "T" => (Polynomial.X : Polynomial A)
local notation "H" => Ideal.affineBlowup J T (Localization.Away T)
local notation "N" => Localization.Away (algebraMap (Polynomial A) H (Polynomial.C d))
local notation "j" => (algebraMap H N)
local notation "i" => (algebraMap (Polynomial A) H)

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]
variable (ha : ∀ axisIdx : Fin 2, Polynomial.C (coord (MvPolynomial.X axisIdx)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)

def originalNativePrunedAffineRatioMap : Q →+* N :=
  (nativeTensorToPrunedAffine J d coord ha hD).comp (tauTensorLeft (k := k) d)

theorem native_pruned_affine_ratio_preserves_parameter_ring :
    (originalNativePrunedAffineRatioMap J d coord ha hD).comp MvPolynomial.C =
      ((j).comp i).comp (Polynomial.mapRingHom (algebraMap k A)) := by
  let b : Q →+* N := originalNativePrunedAffineRatioMap J d coord ha hD
  apply Polynomial.ringHom_ext
  · intro a
    change b (MvPolynomial.C (Polynomial.C a)) =
      j (i (Polynomial.map (algebraMap k A) (Polynomial.C a)))
    have h₁ : b (MvPolynomial.C (Polynomial.C a)) =
        nativeTensorRatioCoeff J d coord ha (MvPolynomial.C (Polynomial.C a)) :=
      native_tensor_to_pruned_affine_left J d coord ha hD _
    have h₂ : nativeTensorRatioCoeff J d coord ha (MvPolynomial.C (Polynomial.C a)) =
        nativePrunedOldCoeff J d (algebraMap k A a) :=
      (MvPolynomial.eval₂Hom_C _ _ _).trans (Polynomial.eval₂_C _ _)
    rw [Polynomial.map_C]
    exact h₁.trans h₂
  · change b (MvPolynomial.C (Polynomial.X : Polynomial k)) =
      j (i (Polynomial.map (algebraMap k A) (Polynomial.X : Polynomial k)))
    rw [Polynomial.map_X]
    exact (native_tensor_to_pruned_affine_left J d coord ha hD _).trans
      (native_tensor_ratio_coeff_parameter J d coord ha)

theorem native_pruned_affine_ratio_reads_axes (j₀ : Fin 2) :
    originalNativePrunedAffineRatioMap J d coord ha hD (MvPolynomial.X j₀) =
      nativePrunedRatio J d coord j₀ (ha j₀) :=
  (native_tensor_to_pruned_affine_left J d coord ha hD _).trans
    (native_tensor_ratio_coeff_X J d coord ha j₀)

end
end BiranII.OriginalNativePrunedAffineRatioMap
