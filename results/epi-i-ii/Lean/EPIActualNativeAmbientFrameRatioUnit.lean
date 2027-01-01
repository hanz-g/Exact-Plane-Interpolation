import EPIActualNativeAmbientHomFrameValue

/-! The literal scalar relating two actual ambient unit frames is
a unit. No independently chosen transition coefficient is needed. -/
noncomputable section
namespace EPI.ActualOpenModuleFrame
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem ambient_frame_direct_basis {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    Function.Bijective (fun r : Γ(X,U) => r • ambientCompatibleFrameSection M U e) := by
  have h := ambientCompatibleFrameSection_bijective M U e U le_rfl
  let j : U ⟶ U := homOfLE le_rfl
  have hj : j = 𝟙 U := Subsingleton.elim _ _
  have hRes : M.presheaf.map j.op (ambientCompatibleFrameSection M U e) =
      ambientCompatibleFrameSection M U e := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) _
  change Function.Bijective (fun r : Γ(X,U) => r • M.presheaf.map j.op (ambientCompatibleFrameSection M U e)) at h
  rw [hRes] at h
  exact h

theorem actual_native_ambient_frame_ratio_isUnit {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (a b : O U.toScheme ≅ M.restrict U.ι) (r : Γ(X,U))
    (h : ambientCompatibleFrameSection M U a = r • ambientCompatibleFrameSection M U b) :
    IsUnit r := by
  obtain ⟨s,hs⟩ := (ambient_frame_direct_basis M U a).surjective (ambientCompatibleFrameSection M U b)
  have h₁ : (s*r) • ambientCompatibleFrameSection M U b =
      (1 : Γ(X,U)) • ambientCompatibleFrameSection M U b := by
    change s • ambientCompatibleFrameSection M U a = ambientCompatibleFrameSection M U b at hs
    calc
      _ = s • (r • ambientCompatibleFrameSection M U b) := mul_smul _ _ _
      _ = s • ambientCompatibleFrameSection M U a := congrArg (s • ·) h.symm
      _ = ambientCompatibleFrameSection M U b := hs
      _ = _ := (one_smul Γ(X,U) _).symm
  have h₂ : s*r=1 := (ambient_frame_direct_basis M U b).injective h₁
  exact ⟨⟨r,s,(mul_comm r s).trans h₂,h₂⟩,rfl⟩

end EPI.ActualOpenModuleFrame
