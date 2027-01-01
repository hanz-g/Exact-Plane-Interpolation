import EPIActualNativeAffineClosedConormalTilde
import EPIActualNativeAffineIdealTildeSectionTrace
import EPIActualNativePulledFrameUnit

/-! Two typed map-level traces of the same actual closed affine
cotangent comparison. Keep the native ideal-unit and cotangent-module
unit computations separate to avoid unfolding the entire composite
at a single reduction boundary. -/
noncomputable section
namespace EPI.ActualNativeAffineClosedConormalUnitTraceParts
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAffineIdealTilde EPI.ActualNativeAffineIdealTildeSectionTrace
open EPI.ActualAffineTildePullbackThin EPI.ActualAffineQuotientIdealCotangentModule
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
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

/-- After the first actual included ideal tilde map and the actual
scalar extension pullback comparison, the included ideal section is
the literal unit tensor. -/
theorem actual_native_affine_closed_ideal_extended_unit_read (x : J) :
    ((actualTildeFunctorCompPullbackIso (q J)).app (M J)).hom.app ⊤
      (((Scheme.Modules.pullback (f J)).map (actualNativeAffineIdealIsoTilde I J hTop).hom).app ⊤
        (actualNativePullSection (f J) I.sheaf ⊤ (actualSpecIdealTopSectionEquiv I J hTop x))) =
      tilde.toOpen (T J) ⊤ ((1 : Q J) ⊗ₜ[R,(q J).hom] x) := by
  let s := actualSpecIdealTopSectionEquiv I J hTop x
  let t := tilde.toOpen (M J) ⊤ x
  let a := (actualNativeAffineIdealIsoTilde I J hTop).hom
  let E := (actualTildeFunctorCompPullbackIso (q J)).app (M J)
  have hs : a.app ⊤ s=t := actual_native_affine_ideal_tilde_hom_top I J hTop x
  have hMap : ((Scheme.Modules.pullback (f J)).map a).app ⊤
      (actualNativePullSection (f J) I.sheaf ⊤ s) =
      actualNativePullSection (f J) (tilde (M J)) ⊤ (a.app ⊤ s) :=
    actual_native_pull_section_map (f J) a ⊤ s
  have hE : E.hom.app ⊤ (actualNativePullSection (f J) (tilde (M J)) ⊤ t) =
      tilde.toOpen (T J) ⊤ ((1 : Q J) ⊗ₜ[R,(q J).hom] x) :=
    actual_tilde_pullback_iso_hom_unit_toOpen (q J) (M J) x
  exact (congrArg (E.hom.app ⊤).hom
    (hMap.trans (congrArg (actualNativePullSection (f J) (tilde (M J)) ⊤) hs))).trans hE

/-- Native tilde map on global sections, with an abstract module
arrow to keep the exact same scalar-module read opaque. -/
theorem actual_native_tilde_map_top_value
    {S : CommRingCat.{u}} {A B : ModuleCat.{u} S} (m : A ⟶ B) (x : A) :
    ((tilde.functor S).map m).app ⊤ (tilde.toOpen A ⊤ x) =
      tilde.toOpen B ⊤ (m x) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app m (⊤ : TopologicalSpace.Opens (PrimeSpectrum S))) x

/-- The second, independently typed, map sends the literal unit
tensor in the actual scalar extension to the literal cotangent class. -/
theorem actual_native_tilde_cotangent_tensor_unit_read (x : J) :
    ((tilde.functor (Q J)).map (actualExtendScalarsIdealCotangentIso J).hom).app ⊤
      (tilde.toOpen (T J) ⊤ ((1 : Q J) ⊗ₜ[R,(q J).hom] x)) =
      tilde.toOpen (C J) ⊤ (J.toCotangent x) := by
  let z : T J := (1 : Q J) ⊗ₜ[R,(q J).hom] x
  let m : T J ⟶ C J := (actualExtendScalarsIdealCotangentIso J).hom
  have hz : m z=J.toCotangent x := actualExtendScalarsIdealCotangentIso_hom_unit J x
  exact (actual_native_tilde_map_top_value m z).trans
    (congrArg (tilde.toOpen (C J) ⊤).hom hz)

end EPI.ActualNativeAffineClosedConormalUnitTraceParts
