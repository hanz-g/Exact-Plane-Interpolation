import BiranIIOriginalNativeTauTensorForward
import Mathlib.RingTheory.TensorProduct.Maps

/-! The reverse preserves the original localized coefficient morphism and
uses literal fractions in the native affine blowup, not new ratio symbols. -/
namespace BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativeTauTensorForward
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

local instance (k : Type u) [Field k] :
    Algebra (AxisPolynomial k) (RelativeRatios k) := (scaledAxisMap k).toAlgebra

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (J : Ideal (Polynomial A)) (d : A)
local notation "P" => AxisPolynomial k
local notation "Q" => RelativeRatios k
local notation "T" => (Polynomial.X : Polynomial A)
local notation "H" => Ideal.affineBlowup J T (Localization.Away T)
local notation "m" => (algebraMap (Polynomial A) H (Polynomial.C d))
local notation "N" => Localization.Away m
local notation "D" => Localization.Away d

private abbrev jH : H →+* N := algebraMap H N
private abbrev jP : Polynomial A →+* H := algebraMap (Polynomial A) H

def nativePrunedOldCoeff : A →+* N := (jH J d).comp ((jP J).comp Polynomial.C)

def nativePrunedLocalizedCoeff : D →+* N :=
  IsLocalization.Away.lift d (g := nativePrunedOldCoeff J d)
    (IsLocalization.Away.algebraMap_isUnit (S := N) m)

theorem native_pruned_localized_coeff_read (a : A) :
    nativePrunedLocalizedCoeff J d (algebraMap A D a) =
      (jH J d) ((jP J) (Polynomial.C a)) :=
  IsLocalization.Away.lift_eq d _ a

variable (coord : AxisPolynomial k →ₐ[k] A)
local notation "x" i:arg => (Polynomial.C (coord (MvPolynomial.X i)))

def nativePrunedRatio (i : Fin 2) (hi : x i ∈ J) : N :=
  (jH J d) (⟨TauCeti.Localization.divBy (x i) T, Ideal.divBy_mem_affineBlowup hi⟩ : H)

theorem native_pruned_ratio_product (i : Fin 2) (hi : x i ∈ J) :
    (jH J d) ((jP J) T) * nativePrunedRatio J d coord i hi =
      (jH J d) ((jP J) (x i)) := by
  let a : H := ⟨TauCeti.Localization.divBy (x i) T, Ideal.divBy_mem_affineBlowup hi⟩
  have h : (jP J) T * a = (jP J) (x i) :=
    Ideal.algebraMap_mul_algHom_divBy (AlgHom.id (Polynomial A) H) hi
  exact (map_mul (jH J d) ((jP J) T) a).symm.trans (congrArg (jH J d) h)

def nativeTensorRatioCoeff (ha : ∀ i : Fin 2, x i ∈ J) : Q →+* N :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom ((nativePrunedOldCoeff J d).comp (algebraMap k A))
      ((jH J d) ((jP J) T)))
    (fun i => nativePrunedRatio J d coord i (ha i))

theorem native_tensor_ratio_coeff_X (ha : ∀ i : Fin 2, x i ∈ J) (i : Fin 2) :
    nativeTensorRatioCoeff J d coord ha (MvPolynomial.X i) =
      nativePrunedRatio J d coord i (ha i) := MvPolynomial.eval₂Hom_X' _ _ _

theorem native_tensor_ratio_coeff_parameter (ha : ∀ i : Fin 2, x i ∈ J) :
    nativeTensorRatioCoeff J d coord ha (MvPolynomial.C Polynomial.X) =
      (jH J d) ((jP J) T) :=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (Polynomial.eval₂_X _ _)

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]

theorem native_tensor_reverse_axis_compat
    (ha : ∀ i : Fin 2, x i ∈ J)
    (hD : algebraMap P D = (algebraMap A D).comp coord.toRingHom) :
    (nativeTensorRatioCoeff J d coord ha).comp (scaledAxisMap k) =
      (nativePrunedLocalizedCoeff J d).comp (algebraMap P D) := by
  let l : Q →+* N := nativeTensorRatioCoeff J d coord ha
  let g : D →+* N := nativePrunedLocalizedCoeff J d
  apply MvPolynomial.ringHom_ext
  · intro a
    change l (scaledAxisMap k (MvPolynomial.C a)) = g (algebraMap P D (MvPolynomial.C a))
    have h₁ : scaledAxisMap k (MvPolynomial.C a) = MvPolynomial.C (Polynomial.C a) :=
      MvPolynomial.eval₂Hom_C _ _ _
    have h₂ : l (MvPolynomial.C (Polynomial.C a)) =
        nativePrunedOldCoeff J d (algebraMap k A a) :=
      (MvPolynomial.eval₂Hom_C _ _ _).trans (Polynomial.eval₂_C _ _)
    have h₃ : algebraMap P D (MvPolynomial.C a) =
        algebraMap A D (coord (MvPolynomial.C a)) := RingHom.congr_fun hD _
    have h₄ : coord (MvPolynomial.C a) = algebraMap k A a := coord.commutes a
    rw [h₁, h₂, h₃, h₄]
    exact (native_pruned_localized_coeff_read J d (algebraMap k A a)).symm
  · intro i
    change l (scaledAxisMap k (MvPolynomial.X i)) = g (algebraMap P D (MvPolynomial.X i))
    have h₁ : scaledAxisMap k (MvPolynomial.X i) =
        MvPolynomial.C Polynomial.X * MvPolynomial.X i := MvPolynomial.eval₂Hom_X' _ _ _
    have h₃ : algebraMap P D (MvPolynomial.X i) =
        algebraMap A D (coord (MvPolynomial.X i)) := RingHom.congr_fun hD _
    rw [h₁, map_mul, h₃]
    have h₄ : l (MvPolynomial.C Polynomial.X) = (jH J d) ((jP J) T) :=
      native_tensor_ratio_coeff_parameter J d coord ha
    have h₅ : l (MvPolynomial.X i) = nativePrunedRatio J d coord i (ha i) :=
      native_tensor_ratio_coeff_X J d coord ha i
    rw [h₄, h₅]
    exact (native_pruned_ratio_product J d coord i (ha i)).trans
      (native_pruned_localized_coeff_read J d (coord (MvPolynomial.X i))).symm

private def reverseAlg (ha : ∀ i : Fin 2, x i ∈ J)
    (hD : algebraMap P D = (algebraMap A D).comp coord.toRingHom) :
    let _ : Algebra P N := ((nativePrunedLocalizedCoeff J d).comp (algebraMap P D)).toAlgebra
    Q ⊗[P] D →ₐ[P] N := by
  let _ : Algebra P N := ((nativePrunedLocalizedCoeff J d).comp (algebraMap P D)).toAlgebra
  let l : Q →ₐ[P] N :=
    { nativeTensorRatioCoeff J d coord ha with
      commutes' := fun z => RingHom.congr_fun (native_tensor_reverse_axis_compat J d coord ha hD) z }
  let g : D →ₐ[P] N :=
    { nativePrunedLocalizedCoeff J d with commutes' := fun _ => rfl }
  exact Algebra.TensorProduct.lift l g (fun _ _ => Commute.all _ _)

def nativeTensorToPrunedAffine
    (ha : ∀ i : Fin 2, x i ∈ J)
    (hD : algebraMap P D = (algebraMap A D).comp coord.toRingHom) :
    Q ⊗[P] D →+* N := by
  let _ : Algebra P N := ((nativePrunedLocalizedCoeff J d).comp (algebraMap P D)).toAlgebra
  exact (reverseAlg J d coord ha hD).toRingHom

theorem native_tensor_to_pruned_affine_left
    (ha : ∀ i : Fin 2, x i ∈ J)
    (hD : algebraMap P D = (algebraMap A D).comp coord.toRingHom) (w : Q) :
    nativeTensorToPrunedAffine J d coord ha hD (w ⊗ₜ[P] (1 : D)) =
      nativeTensorRatioCoeff J d coord ha w := by
  unfold nativeTensorToPrunedAffine reverseAlg
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]
  rfl

theorem native_tensor_to_pruned_affine_right
    (ha : ∀ i : Fin 2, x i ∈ J)
    (hD : algebraMap P D = (algebraMap A D).comp coord.toRingHom) (w : D) :
    nativeTensorToPrunedAffine J d coord ha hD ((1 : Q) ⊗ₜ[P] w) =
      nativePrunedLocalizedCoeff J d w := by
  unfold nativeTensorToPrunedAffine reverseAlg
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul]
  rfl

end
end BiranII.OriginalNativeTauTensorReverse
