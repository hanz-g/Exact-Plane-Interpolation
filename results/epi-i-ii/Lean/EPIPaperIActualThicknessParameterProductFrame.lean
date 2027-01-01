import EPIPaperIThicknessFamily
import EPIActualNativeGlobalRegularPrincipalIdealIso
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! A native product frame for the actual semistable total curve, with
its literal parameter t and native sheaf inclusion. This retains the
normalization that a Picard-class equality alone forgets. -/
namespace EPI.Incidence.Coble.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.ActualNativeGlobalRegularPrincipalIdealIso
universe u

theorem Family.actual_parameter_product_frame
    {K : Type u} [Field K] {X : Scheme.{u}}
    {p : X ⟶ SpecOf (PowerSeries K)} {D O E : X.IdealSheafData}
    (c : Family p D O E) :
    let q := D.subschemeι
    let t : Γ(D.subscheme,⊤) :=
      (q ≫ p).appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv PowerSeries.X)
    ∃ e : SheafOfModules.unit D.subscheme.ringCatSheaf ≅
        ((O.comap q)*(E.comap q)).sheaf,
      e.hom ≫ ((O.comap q)*(E.comap q)).sheafι =
        AlgebraicGeometry.Scheme.Modules.globalSectionsSmul (X := D.subscheme)
          (SheafOfModules.unit D.subscheme.ringCatSheaf) t := by
  let q := D.subschemeι
  let f := q ≫ p
  let _ : Flat f := c.flat
  let α : Γ(SpecOf (PowerSeries K),⊤) :=
    (Scheme.ΓSpecIso (.of (PowerSeries K))).inv PowerSeries.X
  let t : Γ(D.subscheme,⊤) := f.appTop α
  let e₀ : PowerSeries K ≃+* Γ(SpecOf (PowerSeries K),⊤) :=
    (Scheme.ΓSpecIso (.of (PowerSeries K))).commRingCatIsoToRingEquiv.symm
  let _ : IsDomain Γ(SpecOf (PowerSeries K),⊤) :=
    Function.Injective.isDomain e₀.symm e₀.symm.injective
  have hα : IsSMulRegular Γ(SpecOf (PowerSeries K),⊤) α := by
    apply IsSMulRegular.of_ne_zero
    change e₀ (PowerSeries.X : PowerSeries K) ≠ 0
    exact (map_ne_zero_iff e₀ e₀.injective).mpr PowerSeries.X_ne_zero
  have hAff (U : D.subscheme.affineOpens) :
      IsSMulRegular Γ(D.subscheme,U.val) (D.subscheme.presheaf.map U.val.leTop.op t) := by
    change IsSMulRegular Γ(D.subscheme,U.val) (f.appLE ⊤ U.val le_top α)
    exact f.isSMulRegular_appLE (isAffineOpen_top _) U.property le_top hα
  have hReg (U : D.subscheme.Opens) :
      IsRegular (D.subscheme.presheaf.map U.leTop.op t) :=
    (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
      (Scheme.isSMulRegular_map_of_forall_affineOpens (show U ≤ (⊤ : D.subscheme.Opens) from le_top) (a := t) (fun W _ => hAff W))
  have hProd : (principal (PowerSeries.X : PowerSeries K)).comap f =
      (O.comap q)*(E.comap q) := by
    calc
      _ = ((principal (PowerSeries.X : PowerSeries K)).comap p).comap q := comap_comp _ _ _
      _ = (O*E).comap q := congrArg (fun I : X.IdealSheafData => I.comap q) c.divisor
      _ = _ := comap_mul O E q
  change ∃ e : SheafOfModules.unit D.subscheme.ringCatSheaf ≅
      ((O.comap q)*(E.comap q)).sheaf,
    e.hom ≫ ((O.comap q)*(E.comap q)).sheafι =
      AlgebraicGeometry.Scheme.Modules.globalSectionsSmul (X := D.subscheme)
          (SheafOfModules.unit D.subscheme.ringCatSheaf) t
  apply exists_actual_native_regular_global_principal_ideal_iso _ t hReg
  intro U
  rw [← hProd,principal,BlowCenter.sheaf,ideal_comap_ofIdealTop_map_ΓSpecIso_inv,
    Ideal.map_span,Set.image_singleton]; rfl

end
end EPI.Incidence.Coble.Thickness
