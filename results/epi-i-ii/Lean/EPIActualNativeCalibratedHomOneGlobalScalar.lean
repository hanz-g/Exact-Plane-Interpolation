import EPIActualNativeGlobalIsoAnyFrameScalar
import EPIActualNativeAmbientHomFrameValue

/-! Compare genuine native local Hom coefficients in two cofinally
framed lines after the actual calibrated source/target iso to the
same common line. The product of the raw coefficient and the physical
target factor is the restriction of one GLOBAL scalar. No assumption
that the local target factors are equal or unit one. -/
noncomputable section
namespace EPI.ActualNativeHomGlobalIsoScalar
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPI.ActualNativeFramedCoefficientTransition EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem calibrated_ambient_scalar_injective {X : Scheme.{u}} (P : X.Modules) (U : X.Opens)
    (w : O U.toScheme ≅ P.restrict U.ι) :
    Function.Injective (fun r : Γ(X,U) => r • ambientCompatibleFrameSection P U w) := by
  have h := ambientCompatibleFrameSection_bijective P U w U le_rfl
  let j : U ⟶ U := homOfLE le_rfl
  have hj : j=𝟙 U := Subsingleton.elim _ _
  have hRes : P.presheaf.map j.op (ambientCompatibleFrameSection P U w)=
      ambientCompatibleFrameSection P U w := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (P.presheaf.map_id (op U)) _
  change Function.Bijective (fun r : Γ(X,U) => r • P.presheaf.map j.op
    (ambientCompatibleFrameSection P U w)) at h
  rw [hRes] at h
  exact h.injective

theorem exists_actual_native_calibrated_Hom_one_global_scalar
    {X : Scheme.{u}} (A B P : X.Modules) (hA : HasNativeCofinalFrames A)
    (eA : A≅P) (eB : B≅P) (m : A ⟶ B) :
    ∃ c : Γ(X,⊤), ∀ (U : X.Opens)
      (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
      (w : O U.toScheme ≅ P.restrict U.ι) (r s : Γ(X,U)),
      eA.hom.app U (ambientCompatibleFrameSection A U a)=ambientCompatibleFrameSection P U w →
      eB.hom.app U (ambientCompatibleFrameSection B U b)=s • ambientCompatibleFrameSection P U w →
      (nativeLinearHomModuleSheaf A B).presheaf.map U.leTop.op
        (nativeGlobalLinearHomSectionsEquiv A B m)=r • nativeLinearHomFrameSection A B U a b →
      r*s=X.presheaf.map U.leTop.op c := by
  let e : A≅B := eA ≪≫ eB.symm
  obtain ⟨c,hc⟩ := exists_actual_native_Hom_scalar_for_all_local_coefficients A B hA e m
  refine ⟨c,?_⟩
  intro U a b w r s ha hb hm
  let q := ambientNativeHomFrameCoefficient e.hom U a b
  let x := ambientCompatibleFrameSection A U a
  let y := ambientCompatibleFrameSection B U b
  let z := ambientCompatibleFrameSection P U w
  have hFrame : e.hom.app U x=q • y := actual_native_ambient_Hom_frame_value e.hom U a b
  have hComp : e.hom≫eB.hom=eA.hom := by
    change (eA.hom≫eB.inv)≫eB.hom=eA.hom
    rw [Category.assoc,eB.inv_hom_id,Category.comp_id]
  have hApp : eB.hom.app U (e.hom.app U x)=eA.hom.app U x :=
    congrArg (fun k : A ⟶ P => k.app U x) hComp
  have hEq : z=(q*s) • z :=
    ha.symm.trans (hApp.symm.trans ((congrArg (eB.hom.app U).hom hFrame).trans
      ((eB.hom.app_smul q y).trans ((congrArg (q • ·) hb).trans (smul_smul _ _ _)))))
  have hOne : q*s=1 :=
    (calibrated_ambient_scalar_injective P U w) (hEq.symm.trans (one_smul _ _).symm)
  calc
    _ = (X.presheaf.map U.leTop.op c*q)*s := congrArg (·*s) (hc U a b r hm)
    _ = X.presheaf.map U.leTop.op c*(q*s) := mul_assoc _ _ _
    _ = _ := (congrArg (X.presheaf.map U.leTop.op c*·) hOne).trans (mul_one _)

end EPI.ActualNativeHomGlobalIsoScalar
