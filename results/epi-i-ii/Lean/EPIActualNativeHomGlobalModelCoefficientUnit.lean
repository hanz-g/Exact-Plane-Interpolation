import EPIActualClosedBoundaryCoordinateReadback
import EPIActualNativeAmbientFrameRatioUnit
import EPIActualNativeLineTensorCancelAmbientCoefficient

/-! A global native sheaf isomorphism (not merely a global-section
linear equivalence) compares the actual physical Hom frame to any
other full-open frame by a unit of the actual section ring. On each
open the scalar multiplying the model coefficient is one fixed
unit, independent of the global Hom section. -/
noncomputable section
namespace EPI.ActualNativeAmbientHomCoefficientOverlap
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativeLineHomCancellation
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_global_iso_frame_coefficient_isUnit
    {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (a : O U.toScheme ≅ M.restrict U.ι) (b : O U.toScheme ≅ N.restrict U.ι) :
    IsUnit (ambientNativeHomFrameCoefficient e.hom U a b) := by
  let a' := a ≪≫ (restrictFunctor U.ι).mapIso e
  let s := (M.restrict U.ι).unitHomEquivTop a.hom
  have h : ambientCompatibleFrameSection N U a' = e.hom.app U (ambientCompatibleFrameSection M U a) :=
    EPI.ActualClosedBoundary.nativeOpenTopLinearEquiv_natural e.hom U s
  exact actual_native_ambient_frame_ratio_isUnit N U a' b _
    (h.trans (actual_native_ambient_Hom_frame_value e.hom U a b))

theorem actual_native_Hom_coefficient_from_global_model_iso
    {X : Scheme.{u}} (A B N : X.Modules)
    (e : nativeLinearHomModuleSheaf A B ≅ N) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (n : O U.toScheme ≅ N.restrict U.ι) :
    ∃ u : Γ(X,U), IsUnit u ∧
      ∀ (m : A ⟶ B) (c : Γ(X,U)),
        N.presheaf.map U.leTop.op (e.hom.app ⊤ (nativeGlobalLinearHomSectionsEquiv A B m)) =
          c • ambientCompatibleFrameSection N U n →
        ambientNativeHomFrameCoefficient m U a b = u*c := by
  let H := nativeLinearHomModuleSheaf A B
  let z := nativeLinearHomFrame A B U a b
  let u := ambientNativeHomFrameCoefficient e.inv U n z
  refine ⟨u,actual_native_global_iso_frame_coefficient_isUnit e.symm U n z,?_⟩
  intro m c hc
  let s := nativeGlobalLinearHomSectionsEquiv A B m
  let w := nativeLinearHomFrameSection A B U a b
  let r := ambientNativeHomFrameCoefficient m U a b
  have hFrame : e.inv.app U (ambientCompatibleFrameSection N U n)=u • w :=
    (actual_native_ambient_Hom_frame_value e.inv U n z).trans
      (congrArg (u • ·) (native_linearHom_frame_ambient_section A B U a b))
  have hNat : e.inv.app U (N.presheaf.map U.leTop.op (e.hom.app ⊤ s)) =
      H.presheaf.map U.leTop.op (e.inv.app ⊤ (e.hom.app ⊤ s)) :=
    ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality U.leTop.op) (e.hom.app ⊤ s)
  have hInv : e.inv.app ⊤ (e.hom.app ⊤ s)=s :=
    congrArg (fun q : H ⟶ H => q.app ⊤ s) e.hom_inv_id
  have hComp : e.inv.app U (N.presheaf.map U.leTop.op (e.hom.app ⊤ s)) =
      H.presheaf.map U.leTop.op s :=
    hNat.trans (congrArg (H.presheaf.map U.leTop.op).hom hInv)
  have hActual := actual_native_Hom_restriction_reads_ambient_coefficient A B m U a b
  have hVal : r • w = (u*c) • w := by
    calc
      _ = H.presheaf.map U.leTop.op s := hActual.symm
      _ = e.inv.app U (N.presheaf.map U.leTop.op (e.hom.app ⊤ s)) := hComp.symm
      _ = e.inv.app U (c • ambientCompatibleFrameSection N U n) := congrArg (e.inv.app U).hom hc
      _ = c • (u • w) := (e.inv.app_smul _ _).trans (congrArg (c • ·) hFrame)
      _ = (u*c) • w := (smul_smul _ _ _).trans (congrArg (· • w) (mul_comm c u))
  let j : U ⟶ U := homOfLE le_rfl
  have hj : j=𝟙 U := Subsingleton.elim _ _
  have hRes : H.presheaf.map j.op w=w := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (H.presheaf.map_id (op U)) w
  apply (native_linearHom_frame_section_is_basis A B U a b U le_rfl).injective
  change r • H.presheaf.map j.op w=(u*c) • H.presheaf.map j.op w
  rw [hRes]
  exact hVal

end EPI.ActualNativeAmbientHomCoefficientOverlap
