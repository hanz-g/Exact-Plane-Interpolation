import BiranIIOriginalNativeTauTensorEquivReverseForward
import BiranIIOriginalNativeTauTensorEquivForwardReverse

/-! The two native comparison maps are mutually inverse on the same principal
refinement of the original affine τ chart. Both original localizations remain
visible: the inversion of the chart denominator τ occurs before D(C d). -/
namespace BiranII.OriginalNativeTauTensorEquiv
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
local notation "i" => (algebraMap (Polynomial A) H)
local notation "m" => (i (Polynomial.C d))
local notation "N" => Localization.Away m
local notation "j" => (algebraMap H N)
local notation "D" => Localization.Away d
local notation "E" => Q ⊗[P] D
local notation "t" => (MvPolynomial.C (Polynomial.X : Polynomial k) : Q)

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]
variable [Module.Flat (MvPolynomial (Fin 2) k) (Localization.Away d)]

local notation "l" => (tauTensorLeft (k := k) d)
variable (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
  nativePrunedTauLocalizedCentre (k := k) d) (hx : (Polynomial.X : Polynomial A) ∈ J)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)

local notation "F" => (nativePrunedAffineTauToTensor (k := k) d J hJ hx)
local notation "R" => (nativeTensorToPrunedAffine J d coord ha hD)

def nativePrunedTauTensorEquiv : N ≃+* E where
  toFun := F
  invFun := R
  left_inv := RingHom.congr_fun (native_pruned_tau_reverse_forward J d coord hJ hx ha hD)
  right_inv := RingHom.congr_fun (native_pruned_tau_forward_reverse J d coord hJ hx ha hD)
  map_mul' := (F).map_mul
  map_add' := (F).map_add

theorem native_pruned_tau_tensor_equiv_reads_parameter :
    nativePrunedTauTensorEquiv J d coord hJ hx ha hD (j (i T)) = l t :=
  (native_pruned_tau_tensor_preserves_coeff J d hJ hx T).trans (native_tau_tensor_coeff_X (k := k) d)

theorem native_pruned_tau_tensor_equiv_hom :
    (nativePrunedTauTensorEquiv J d coord hJ hx ha hD).toRingHom = F :=
  rfl

theorem native_pruned_tau_tensor_equiv_inv :
    (nativePrunedTauTensorEquiv J d coord hJ hx ha hD).symm.toRingHom = R :=
  rfl

end
end BiranII.OriginalNativeTauTensorEquiv
