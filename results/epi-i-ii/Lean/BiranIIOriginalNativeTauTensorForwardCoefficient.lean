import BiranIIOriginalNativeTauTensorForward

/-! Literal old coefficient comparison for the forward map on the same native
principal chart. The native localization restriction is used without expanding it. -/
namespace BiranII.OriginalNativeTauTensorEquiv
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
local notation "i" => (algebraMap (Polynomial A) H)
local notation "m" => (i (Polynomial.C d))
local notation "N" => Localization.Away m
local notation "j" => (algebraMap H N)
local notation "D" => Localization.Away d
local notation "E" => Q ⊗[P] D

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]
variable [Module.Flat (MvPolynomial (Fin 2) k) (Localization.Away d)]

abbrev nativePrunedTauLocalizedCentre (d₀ : A)
    [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d₀)] :
    Ideal (Polynomial (Localization.Away d₀)) :=
  Ideal.span (Set.range fun a : Fin 2 =>
    Polynomial.C (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d₀) (MvPolynomial.X a))) ⊔
    Ideal.span ({Polynomial.X} : Set (Polynomial (Localization.Away d₀)))

variable (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
  nativePrunedTauLocalizedCentre (k := k) d) (hx : (Polynomial.X : Polynomial A) ∈ J)
local notation "F" => (nativePrunedAffineTauToTensor (k := k) d J hJ hx)

omit [Algebra k A] in
theorem native_pruned_tau_tensor_preserves_coeff_hom :
    (F).comp ((j).comp i) = nativeTauTensorCoeff (k := k) d := by
  let a : H →+* E := nativeAffineTauToTensor (k := k) d J hJ hx
  let F₀ : N →+* E := F
  let j₀ : H →+* N := j
  let i₀ : Polynomial A →+* H := i
  have h₀ : F₀.comp j₀ = a := native_pruned_affine_tau_to_tensor_restricts (k := k) d J hJ hx
  have h₁ : a.comp i₀ = nativeTauTensorCoeff (k := k) d :=
    RingHom.ext (native_affine_tau_to_tensor_coeff (k := k) d J hJ hx)
  change (F₀.comp j₀).comp i₀ = nativeTauTensorCoeff (k := k) d
  exact (congrArg (fun b : H →+* E => b.comp i₀) h₀).trans h₁

omit [Algebra k A] in
theorem native_pruned_tau_tensor_preserves_coeff (z : Polynomial A) :
    F (j (i z)) = nativeTauTensorCoeff (k := k) d z :=
  RingHom.congr_fun (native_pruned_tau_tensor_preserves_coeff_hom J d hJ hx) z

end
end BiranII.OriginalNativeTauTensorEquiv
