import TauCeti.RingTheory.ReesAlgebra.AffineBlowup
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! On a fixed original polynomial affine marked chart the map into the
scaled-axis tensor model extends to the *actual* native τ-chart and its
principal refinement. The local two-axis ideal must be read from the original
center before invoking this construction. No inverse or global section asserted. -/
namespace BiranII.OriginalNativeTauTensorForward
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

abbrev AxisPolynomial (k : Type u) [Field k] := MvPolynomial (Fin 2) k
abbrev RelativeRatios (k : Type u) [Field k] := MvPolynomial (Fin 2) (Polynomial k)

def scaledAxisMap (k : Type u) [Field k] : AxisPolynomial k →+* RelativeRatios k :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (fun i => MvPolynomial.C Polynomial.X * MvPolynomial.X i)

local instance scaledAxisAlgebra (k : Type u) [Field k] :
    Algebra (AxisPolynomial k) (RelativeRatios k) := (scaledAxisMap k).toAlgebra

variable {k A : Type u} [Field k] [CommRing A] (d : A)
variable [Algebra (AxisPolynomial k) (Localization.Away d)]
local notation "P" => AxisPolynomial k
local notation "Q" => RelativeRatios k
local notation "D" => Localization.Away d
local notation "E" => Q ⊗[P] D
local notation "T" => (Polynomial.X : Polynomial A)
local notation "t" => (MvPolynomial.C (Polynomial.X : Polynomial k) : Q)

def tauTensorLeft : Q →+* E := Algebra.TensorProduct.includeLeftRingHom
def tauTensorRight : D →+* E := Algebra.TensorProduct.includeRightRingHom

def nativeTauTensorCoeff : Polynomial A →+* E :=
  Polynomial.eval₂RingHom ((tauTensorRight (k := k) d).comp (algebraMap A D))
    (tauTensorLeft (k := k) d t)

theorem native_tau_tensor_coeff_C (a : A) :
    nativeTauTensorCoeff (k := k) d (Polynomial.C a) =
      tauTensorRight (k := k) d (algebraMap A D a) :=
  Polynomial.eval₂_C _ _

theorem native_tau_tensor_coeff_X :
    nativeTauTensorCoeff (k := k) d T = tauTensorLeft (k := k) d t :=
  Polynomial.eval₂_X _ _

private def localizedTauCoeff : Polynomial D →+* E :=
  Polynomial.eval₂RingHom (tauTensorRight (k := k) d) (tauTensorLeft (k := k) d t)

private theorem native_coeff_factors :
    (localizedTauCoeff (k := k) d).comp (Polynomial.mapRingHom (algebraMap A D)) =
      nativeTauTensorCoeff (k := k) d := by
  apply Polynomial.ringHom_ext
  · intro a
    change localizedTauCoeff (k := k) d (Polynomial.map (algebraMap A D) (Polynomial.C a)) =
      nativeTauTensorCoeff (k := k) d (Polynomial.C a)
    rw [Polynomial.map_C, native_tau_tensor_coeff_C]
    exact Polynomial.eval₂_C _ _
  · change localizedTauCoeff (k := k) d (Polynomial.map (algebraMap A D) T) =
      nativeTauTensorCoeff (k := k) d T
    rw [Polynomial.map_X, native_tau_tensor_coeff_X]
    exact Polynomial.eval₂_X _ _

theorem native_tau_tensor_axis (i : Fin 2) :
    tauTensorRight (k := k) d (algebraMap P D (MvPolynomial.X i)) =
      tauTensorLeft (k := k) d t * tauTensorLeft (k := k) d (MvPolynomial.X i) := by
  have h : (tauTensorLeft (k := k) d).comp (algebraMap P Q) =
      (tauTensorRight (k := k) d).comp (algebraMap P D) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hx := (RingHom.congr_fun h (MvPolynomial.X i)).symm
  change tauTensorRight (k := k) d (algebraMap P D (MvPolynomial.X i)) =
    tauTensorLeft (k := k) d (scaledAxisMap k (MvPolynomial.X i)) at hx
  exact hx.trans <| (congrArg (tauTensorLeft (k := k) d)
    (MvPolynomial.eval₂Hom_X' _ _ i)).trans (map_mul _ _ _)

variable (J : Ideal (Polynomial A))
private abbrev nativeLocalizedFirstIdeal : Ideal (Polynomial D) :=
  Ideal.span (Set.range fun i : Fin 2 =>
    Polynomial.C (algebraMap P D (MvPolynomial.X i))) ⊔
    Ideal.span ({Polynomial.X} : Set (Polynomial D))

theorem native_tau_tensor_center_image
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A D)) = nativeLocalizedFirstIdeal (k := k) d) (hx : T ∈ J) :
    J.map (nativeTauTensorCoeff (k := k) d) =
      Ideal.span ({nativeTauTensorCoeff (k := k) d T} : Set E) := by
  let b : Polynomial D →+* E := localizedTauCoeff (k := k) d
  let a : Polynomial A →+* E := nativeTauTensorCoeff (k := k) d
  have he : J.map a = (nativeLocalizedFirstIdeal (k := k) d).map b :=
    (congrArg (fun f : Polynomial A →+* E => J.map f) (native_coeff_factors (k := k) d).symm).trans
      ((Ideal.map_map (I := J) (Polynomial.mapRingHom (algebraMap A D)) b).symm.trans
        (congrArg (Ideal.map b) hJ))
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [he, nativeLocalizedFirstIdeal, Ideal.map_sup, sup_le_iff]
    constructor
    · apply (Ideal.map_le_iff_le_comap).mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change b (Polynomial.C (algebraMap P D (MvPolynomial.X i))) ∈ Ideal.span ({a T} : Set E)
      have hC : b (Polynomial.C (algebraMap P D (MvPolynomial.X i))) =
          tauTensorRight (k := k) d (algebraMap P D (MvPolynomial.X i)) := Polynomial.eval₂_C _ _
      have ha : a T = tauTensorLeft (k := k) d t := native_tau_tensor_coeff_X (k := k) d
      rw [hC, native_tau_tensor_axis, ha]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · apply (Ideal.map_le_iff_le_comap).mpr
      apply Ideal.span_le.mpr
      intro z hz
      have h : z = (Polynomial.X : Polynomial D) := Set.mem_singleton_iff.mp hz
      subst z
      change b Polynomial.X ∈ Ideal.span ({a T} : Set E)
      have hX : b Polynomial.X = tauTensorLeft (k := k) d t := Polynomial.eval₂_X _ _
      have ha : a T = tauTensorLeft (k := k) d t := native_tau_tensor_coeff_X (k := k) d
      rw [hX, ha]
      exact Ideal.subset_span (Set.mem_singleton _)
  · intro x hx'
    have h : x = a T := Set.mem_singleton_iff.mp hx'
    subst x
    exact Ideal.mem_map_of_mem a hx

variable [Module.Flat (MvPolynomial (Fin 2) k) (Localization.Away d)]

theorem native_tau_tensor_parameter_regular :
    IsLeftRegular (nativeTauTensorCoeff (k := k) d T) := by
  rw [native_tau_tensor_coeff_X]
  change IsLeftRegular (algebraMap Q E t)
  have h : t ≠ 0 := by simp
  have hr : IsSMulRegular Q t := (IsRegular.of_ne_zero h).left
  have he : IsSMulRegular E (algebraMap Q E t) := hr.of_flat
  exact he

local notation "H" => Ideal.affineBlowup J T (Localization.Away T)
local notation "m" => (algebraMap (Polynomial A) H (Polynomial.C d))

def nativeAffineTauToTensor
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A D)) = nativeLocalizedFirstIdeal (k := k) d) (hx : T ∈ J) :
    H →+* E := by
  let _ : Algebra (Polynomial A) E := (nativeTauTensorCoeff (k := k) d).toAlgebra
  exact (Ideal.affineBlowupLift J T (Localization.Away T)
    (native_tau_tensor_center_image (k := k) d J hJ hx).le
    (native_tau_tensor_parameter_regular (k := k) d)).toRingHom

theorem native_affine_tau_to_tensor_coeff
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A D)) = nativeLocalizedFirstIdeal (k := k) d) (hx : T ∈ J)
    (z : Polynomial A) :
    nativeAffineTauToTensor (k := k) d J hJ hx (algebraMap (Polynomial A) H z) =
      nativeTauTensorCoeff (k := k) d z := by
  let _ : Algebra (Polynomial A) E := (nativeTauTensorCoeff (k := k) d).toAlgebra
  let g : H →ₐ[Polynomial A] E := Ideal.affineBlowupLift J T (Localization.Away T)
    (native_tau_tensor_center_image (k := k) d J hJ hx).le
    (native_tau_tensor_parameter_regular (k := k) d)
  exact g.commutes z

private theorem nativeDenominatorUnit
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A D)) = nativeLocalizedFirstIdeal (k := k) d) (hx : T ∈ J) :
    IsUnit (nativeAffineTauToTensor (k := k) d J hJ hx m) := by
  rw [native_affine_tau_to_tensor_coeff, native_tau_tensor_coeff_C]
  exact (IsLocalization.Away.algebraMap_isUnit (S := D) d).map (tauTensorRight (k := k) d)

def nativePrunedAffineTauToTensor
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A D)) = nativeLocalizedFirstIdeal (k := k) d) (hx : T ∈ J) :
    Localization.Away m →+* E :=
  IsLocalization.Away.lift m (nativeDenominatorUnit (k := k) d J hJ hx)

theorem native_pruned_affine_tau_to_tensor_restricts
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A D)) = nativeLocalizedFirstIdeal (k := k) d) (hx : T ∈ J) :
    (nativePrunedAffineTauToTensor (k := k) d J hJ hx).comp
      (algebraMap H (Localization.Away m)) = nativeAffineTauToTensor (k := k) d J hJ hx :=
  IsLocalization.Away.lift_comp m _

end
end BiranII.OriginalNativeTauTensorForward
