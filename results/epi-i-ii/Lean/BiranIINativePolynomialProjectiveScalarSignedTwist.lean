import BiranIINativePolynomialProjectiveScalarPositiveTwist
import BiranIINativeSignedProjTensorIso
import EPIActualNativePullbackTensorCofinalIso
import EPIActualPullbackOpenFrame
import EPIActualNativeFrameTransport
import BiranIINativeTotalWeightedLineRetainVertical
import BiranIINativeDomainPlaneHOneZero

/-! Signed scalar twists on the labelled polynomial Proj. The negative twists use the tensor-unit inverse. Over a coefficient domain, including the complete DVR, the scalar-pulled Fin3 line has vanishing H¹. -/
namespace BiranII.NativePolynomialProjectiveScalarTwist
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialProjectiveBaseChange
open EPI.ActualSiteTensorSection EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

/-- Rigid small-variable tensor cancellation: no concrete Proj rings
are unfolded during native pullback tensor elaboration. -/
private theorem actual_native_inverse_line_scalar_cancel
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M₀ P₀ : Y.Modules) (N P : X.Modules)
    (hM₀ : HasNativeCofinalFrames M₀) (hP₀ : HasNativeCofinalFrames P₀)
    (eSrc : siteTensor M₀ P₀ ≅ SheafOfModules.unit Y.ringCatSheaf)
    (eTgt : siteTensor N P ≅ SheafOfModules.unit X.ringCatSheaf)
    (ePos : (Scheme.Modules.pullback f).obj P₀ ≅ P) :
    Nonempty ((Scheme.Modules.pullback f).obj M₀ ≅ N) := by
  let M := (Scheme.Modules.pullback f).obj M₀
  let OX := SheafOfModules.unit X.ringCatSheaf
  obtain ⟨eTens⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames f M₀ P₀ hM₀ hP₀
  let eMP : siteTensor M P ≅ OX :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) ePos.symm ≪≫
      eTens.symm ≪≫ (Scheme.Modules.pullback f).mapIso eSrc ≪≫
      EPI.ActualPullbackOpenFrame.pullbackUnitIso f
  let ePN : siteTensor P N ≅ OX :=
    TauCeti.SheafOfModules.tensorProductComm X.sheaf P N ≪≫ eTgt
  exact ⟨(TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf M).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := M) ePN.symm ≪≫
    (TauCeti.SheafOfModules.tensorProductAssoc X.sheaf M P N).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := N) eMP ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf N⟩

private theorem signedScalarCoordinateCover (σ : Type w) (R : Type (max u w)) [CommRing R] :
    (⨆ i : σ, Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule σ R)
    (fun i : σ => MvPolynomial.X i) (MvPolynomial.irrelevant_eq_span_X σ R).le

section Scalar
variable (σ : Type w) (R S : Type (max u w)) [CommRing R] [CommRing S] [Algebra R S]

local notation "GR" => (MvPolynomial.homogeneousSubmodule σ R)
local notation "GS" => (MvPolynomial.homogeneousSubmodule σ S)
local notation "f" => (nativePolynomialProjectiveScalarProjection σ R S)

theorem actual_native_polynomial_projective_scalar_signed_twist_iso (D : ℤ) :
    Nonempty ((Scheme.Modules.pullback f).obj (Proj.twistingSheaf GR D) ≅
      Proj.twistingSheaf GS D) := by
  cases D with
  | ofNat n =>
    exact ⟨nativePolynomialScalarPositiveTwistIso σ R S n⟩
  | negSucc n =>
    let d := n+1
    let t : ℤ := Int.negSucc n
    have hz : t + (d : ℤ) = 0 := by
      dsimp [t,d]
      omega
    let aR : σ → MvPolynomial σ R := MvPolynomial.X
    let aS : σ → MvPolynomial σ S := MvPolynomial.X
    have haR : ∀ i, aR i ∈ GR 1 := fun i => MvPolynomial.X_mem_homogeneousSubmodule i
    have haS : ∀ i, aS i ∈ GS 1 := fun i => MvPolynomial.X_mem_homogeneousSubmodule i
    have hCovR : (⨆ i, Proj.basicOpen GR (aR i)) = ⊤ := signedScalarCoordinateCover σ R
    have hCovS : (⨆ i, Proj.basicOpen GS (aS i)) = ⊤ := signedScalarCoordinateCover σ S
    let M₀ := Proj.twistingSheaf GR t
    let P₀ := Proj.twistingSheaf GR (d : ℤ)
    let N := Proj.twistingSheaf GS t
    let P := Proj.twistingSheaf GS (d : ℤ)
    let OR := SheafOfModules.unit (Proj GR).ringCatSheaf
    let OS := SheafOfModules.unit (Proj GS).ringCatSheaf
    have hM₀ : HasNativeCofinalFrames M₀ := proj_hasNativeCofinalFrames aR haR hCovR t
    have hP₀ : HasNativeCofinalFrames P₀ := proj_hasNativeCofinalFrames aR haR hCovR (d : ℤ)
    let eSrc : siteTensor M₀ P₀ ≅ OR :=
      Proj.twistingSheaf.nativeSignedProjTensorIso aR haR hCovR t (d : ℤ) ≪≫
        eqToIso (congrArg (Proj.twistingSheaf GR) hz) ≪≫
        (Proj.unitIsoTwistingSheafZero GR).symm
    let eTgt : siteTensor N P ≅ OS :=
      Proj.twistingSheaf.nativeSignedProjTensorIso aS haS hCovS t (d : ℤ) ≪≫
        eqToIso (congrArg (Proj.twistingSheaf GS) hz) ≪≫
        (Proj.unitIsoTwistingSheafZero GS).symm
    let ePos : (Scheme.Modules.pullback f).obj P₀ ≅ P :=
      nativePolynomialScalarPositiveTwistIso σ R S d
    exact actual_native_inverse_line_scalar_cancel f M₀ P₀ N P hM₀ hP₀ eSrc eTgt ePos

end Scalar

theorem actual_native_fin3_scalar_pullback_signed_HOne_zero
    (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (D : ℤ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (nativePolynomialProjectiveScalarProjection (Fin 3) k R)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) k) D)) 1) := by
  obtain ⟨e⟩ := actual_native_polynomial_projective_scalar_signed_twist_iso (Fin 3) k R D
  exact (Scheme.Modules.subsingleton_cohomology_congr e 1).mpr
    (BiranII.NativeDomainPlaneHOneZero.actual_native_domain_plane_signed_HOne_zero R D)

end
end BiranII.NativePolynomialProjectiveScalarTwist
