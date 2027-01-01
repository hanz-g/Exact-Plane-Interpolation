import EPISharedLabelledHyperplane
import EPINativeClosedSubschemeTransport
import BiranIINativeProjectiveHyperplaneAffineCoeffFlexible

namespace BiranII.NativeProjectiveHyperplaneIdealFrameFlexible
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.ProjectiveLabelledHyperplaneIdeal BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
local notation "σ" => (Option (Fin 2))
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "P" => (Proj G)
local notation "B" b:arg => (Away G (MvPolynomial.X b))

abbrev nativeHyperplaneIdeal (a : σ) : (Proj G).IdealSheafData :=
  EPI.Shared.LabelledHyperplane.nativeHyperplaneIdeal (k := k) a

theorem actual_native_hyperplane_ideal_affine_top (a b : σ) :
    let X : Scheme.{u} := Spec (CommRingCat.of (B b))
    let j : X ⟶ P := nativeHyperplaneChart (k := k) b
    let W : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let c : Γ(X,W.val) := (Scheme.ΓSpecIso (CommRingCat.of (B b))).inv
      (TauCeti.MvPolynomial.awayXRatio (R := k) b a)
    let I : X.IdealSheafData := (nativeHyperplaneIdeal (k := k) a).comap j
    I.ideal W = Ideal.span ({c} : Set Γ(X,W.val)) :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_ideal_affine_top (k := k) a b

theorem actual_native_hyperplane_affine_principal (a b : σ) :
    (nativeHyperplaneIdeal (k := k) a).ideal (nativeHyperplaneAffine (k := k) b) =
      Ideal.span ({nativeHyperplaneAffineCoeff (k := k) a b} :
        Set Γ(P,(nativeHyperplaneAffine (k := k) b).val)) :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_affine_principal (k := k) a b

theorem actual_native_hyperplane_affine_regular_frame (a b : σ) :
    (nativeHyperplaneIdeal (k := k) a).ideal (nativeHyperplaneAffine (k := k) b) =
      Ideal.span ({nativeHyperplaneAffineCoeff (k := k) a b} :
        Set Γ(P,(nativeHyperplaneAffine (k := k) b).val)) ∧
    IsSMulRegular Γ(P,(nativeHyperplaneAffine (k := k) b).val)
      (nativeHyperplaneAffineCoeff (k := k) a b) :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_affine_regular_frame (k := k) a b
end
end BiranII.NativeProjectiveHyperplaneIdealFrameFlexible
