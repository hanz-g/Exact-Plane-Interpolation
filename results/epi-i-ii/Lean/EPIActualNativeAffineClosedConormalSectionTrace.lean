import EPIActualNativeAffineClosedConormalUnitTraceParts

/-! Thin composition of the independently typed native included-ideal
unit trace and the literal cotangent tensor-map trace. The public
theorem retains the exact native closed conormal iso. The independent
audit unfolds the native unit literally. -/
noncomputable section
namespace EPI.ActualNativeAffineClosedConormalSectionTrace
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeAffineClosedConormalTilde EPI.ActualNativeAffineIdealTilde
open EPI.ActualAffineTildePullbackThin EPI.ActualAffineQuotientIdealCotangentModule
open EPI.ActualNativeAffineClosedConormalUnitTraceParts EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry ChangeOfRings TensorProduct
set_option autoImplicit false
universe u
variable {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) (J : Ideal R)
variable (hTop : J.map (algebraMap R Γ(Spec R,⊤)) = I.sections ⊤)
private abbrev Q := CommRingCat.of (R ⧸ J)
private abbrev q : R ⟶ Q J := CommRingCat.ofHom (Ideal.Quotient.mk J)
private abbrev f := Spec.map (q J)
private abbrev M := ModuleCat.of R J
private abbrev T := (ModuleCat.extendScalars (q J).hom).obj (M J)
private abbrev C := ModuleCat.of (Q J) J.Cotangent

theorem actual_native_affine_closed_conormal_unit_read (x : J) :
    (actualNativeAffineClosedConormalTildeIso I J hTop).hom.app ⊤
      (actualNativePullSection (f J) I.sheaf ⊤ (actualSpecIdealTopSectionEquiv I J hTop x)) =
      tilde.toOpen (C J) ⊤ (J.toCotangent x) := by
  let a := (actualNativeAffineIdealIsoTilde I J hTop).hom
  let E := (actualTildeFunctorCompPullbackIso (q J)).app (M J)
  let m : tilde (T J) ⟶ tilde (C J) :=
    (tilde.functor (Q J)).map (actualExtendScalarsIdealCotangentIso J).hom
  let s := actualNativePullSection (f J) I.sheaf ⊤ (actualSpecIdealTopSectionEquiv I J hTop x)
  let z := tilde.toOpen (T J) ⊤ ((1 : Q J) ⊗ₜ[R,(q J).hom] x)
  have h₁ : E.hom.app ⊤ (((Scheme.Modules.pullback (f J)).map a).app ⊤ s)=z :=
    actual_native_affine_closed_ideal_extended_unit_read I J hTop x
  have h₂ : m.app ⊤ z=tilde.toOpen (C J) ⊤ (J.toCotangent x) :=
    actual_native_tilde_cotangent_tensor_unit_read J x
  change m.app ⊤ (E.hom.app ⊤ (((Scheme.Modules.pullback (f J)).map a).app ⊤ s)) = _
  exact (congrArg (m.app ⊤).hom h₁).trans h₂

end EPI.ActualNativeAffineClosedConormalSectionTrace
