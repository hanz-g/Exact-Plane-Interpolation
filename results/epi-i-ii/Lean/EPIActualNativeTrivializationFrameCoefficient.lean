import EPIActualNativeAmbientHomFrameValue

/-! Exact coefficient of a genuine native map from its actual local
generator values. In particular two specified global trivializations
can be compared in arbitrary actual local frames without choosing
independent normalization units. -/
namespace EPI.ActualNativeAmbientHomCoefficientOverlap
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_ambient_coefficient_of_frame_value
    {X : Scheme.{u}} {A B : X.Modules} (m : A ⟶ B) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (r : Γ(X,U))
    (h : m.app U (ambientCompatibleFrameSection A U a) =
      r • ambientCompatibleFrameSection B U b) :
    ambientNativeHomFrameCoefficient m U a b = r := by
  let t := ambientCompatibleFrameSection B U b
  let j : U ⟶ U := homOfLE le_rfl
  have hj : j=𝟙 U := Subsingleton.elim _ _
  have hRes : B.presheaf.map j.op t=t := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (B.presheaf.map_id (op U)) t
  apply (ambientCompatibleFrameSection_bijective B U b U le_rfl).injective
  change ambientNativeHomFrameCoefficient m U a b • B.presheaf.map j.op t =
    r • B.presheaf.map j.op t
  rw [hRes]
  exact (actual_native_ambient_Hom_frame_value m U a b).symm.trans h

theorem actual_native_coefficient_of_global_trivialization_comparison
    {X : Scheme.{u}} {A B : X.Modules}
    (e : O X ≅ A) (f : O X ≅ B) (U : X.Opens)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (r : Γ(X,U))
    (ha : e.hom.app U (1 : Γ(X,U)) = ambientCompatibleFrameSection A U a)
    (hb : f.hom.app U (1 : Γ(X,U)) = r • ambientCompatibleFrameSection B U b) :
    ambientNativeHomFrameCoefficient (e.symm ≪≫ f).hom U a b = r := by
  apply actual_native_ambient_coefficient_of_frame_value
  have hI : e.inv.app U (ambientCompatibleFrameSection A U a) = (1 : Γ(X,U)) :=
    (congrArg (e.inv.app U).hom ha).symm.trans
      (congrArg (fun q : O X ⟶ O X => q.app U (1 : Γ(X,U))) e.hom_inv_id)
  change f.hom.app U (e.inv.app U (ambientCompatibleFrameSection A U a)) =
    r • ambientCompatibleFrameSection B U b
  rw [hI]
  exact hb

end
end EPI.ActualNativeAmbientHomCoefficientOverlap
