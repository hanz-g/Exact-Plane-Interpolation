import EPIActualNativeFrameChangeUnit
import EPIActualNativeLaurentChartReadback

/-! Read a genuine global native morphism in two actual local frames.
On a smaller open, its coefficient restricts under the same
structure-ring map; for independently chosen frames, its two
coefficients transform by the actual quotient of the frame units. -/
noncomputable section
namespace EPI.ActualNativeAmbientHomCoefficientOverlap
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeFramedCoefficientTransition
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def ambientNativeHomFrameCoefficient {X : Scheme.{u}} {A B : X.Modules}
    (m : A ⟶ B) (U : X.Opens) (a : O U.toScheme ≅ A.restrict U.ι)
    (b : O U.toScheme ≅ B.restrict U.ι) : Γ(X,U) :=
  U.topIso.hom ((O U.toScheme).unitHomEquivTop
    (a.hom ≫ (restrictFunctor U.ι).map m ≫ b.inv))

theorem actual_native_ambient_Hom_coefficient_restrict
    {X : Scheme.{u}} {A B : X.Modules} (m : A ⟶ B)
    {U V : X.Opens} (h : U ≤ V)
    (a : O V.toScheme ≅ A.restrict V.ι) (b : O V.toScheme ≅ B.restrict V.ι) :
    ambientNativeHomFrameCoefficient m U
      (nativeDirectSubopenFrame h A a) (nativeDirectSubopenFrame h B b) =
      X.presheaf.map (homOfLE h).op (ambientNativeHomFrameCoefficient m V a b) := by
  let c := (O V.toScheme).unitHomEquivTop (a.hom ≫ (restrictFunctor V.ι).map m ≫ b.inv)
  have he : (X.homOfLE h).appTop c =
      U.topIso.inv (X.presheaf.map (homOfLE h).op (V.topIso.hom c)) :=
    (congrArg (X.homOfLE h).appTop (V.topIso.hom_inv_id_apply c)).symm.trans
      (Scheme.homOfLE_appTop_topIso_inv h (V.topIso.hom c))
  exact (congrArg U.topIso.hom ((native_direct_subopen_frame_coefficient h m a b).trans he)).trans
    (U.topIso.inv_hom_id_apply _)

theorem actual_native_ambient_Hom_coefficient_overlap_unit
    {X : Scheme.{u}} {A B : X.Modules} (m : A ⟶ B)
    {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (a₀ : O V₀.toScheme ≅ A.restrict V₀.ι) (a₁ : O V₁.toScheme ≅ A.restrict V₁.ι)
    (b₀ : O V₀.toScheme ≅ B.restrict V₀.ι) (b₁ : O V₁.toScheme ≅ B.restrict V₁.ι) :
    ∃ u w : (Γ(U.toScheme,⊤))ˣ,
      (nativeDirectSubopenFrame h₁ A a₁).hom =
        (O U.toScheme).globalSectionsSmul (↑u : Γ(U.toScheme,⊤)) ≫
          (nativeDirectSubopenFrame h₀ A a₀).hom ∧
      (nativeDirectSubopenFrame h₁ B b₁).hom =
        (O U.toScheme).globalSectionsSmul (↑w : Γ(U.toScheme,⊤)) ≫
          (nativeDirectSubopenFrame h₀ B b₀).hom ∧
      X.presheaf.map (homOfLE h₀).op (ambientNativeHomFrameCoefficient m V₀ a₀ b₀) =
        U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤)) *
          X.presheaf.map (homOfLE h₁).op (ambientNativeHomFrameCoefficient m V₁ a₁ b₁) := by
  let a := nativeDirectSubopenFrame h₀ A a₀
  let a' := nativeDirectSubopenFrame h₁ A a₁
  let b := nativeDirectSubopenFrame h₀ B b₀
  let b' := nativeDirectSubopenFrame h₁ B b₁
  let mU := (restrictFunctor U.ι).map m
  let c₀ : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a.hom ≫ mU ≫ b.inv)
  let c₁ : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a'.hom ≫ mU ≫ b'.inv)
  obtain ⟨u,hu⟩ := actual_native_frame_change_is_unit a a'
  obtain ⟨w,hw⟩ := actual_native_frame_change_is_unit b b'
  have hEq : c₀ * (↑u : Γ(U.toScheme,⊤)) = (↑w : Γ(U.toScheme,⊤)) * c₁ :=
    actual_frame_coefficient_cross_multiply mU a a' b b' _ _ c₀ c₁ hu hw
      (coefficient_comp_target_frame mU a b) (coefficient_comp_target_frame mU a' b')
  have hRatio : c₀ = (↑(u⁻¹*w) : Γ(U.toScheme,⊤))*c₁ := by
    calc
      c₀ = (↑u⁻¹ : Γ(U.toScheme,⊤)) * (c₀ * (↑u : Γ(U.toScheme,⊤))) := by
        rw [mul_comm c₀ (↑u : Γ(U.toScheme,⊤)),← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
      _ = (↑u⁻¹ : Γ(U.toScheme,⊤)) * ((↑w : Γ(U.toScheme,⊤))*c₁) :=
        congrArg ((↑u⁻¹ : Γ(U.toScheme,⊤)) * ·) hEq
      _ = _ := by rw [Units.val_mul,mul_assoc]
  refine ⟨u,w,hu,hw,?_⟩
  rw [← actual_native_ambient_Hom_coefficient_restrict m h₀ a₀ b₀,
    ← actual_native_ambient_Hom_coefficient_restrict m h₁ a₁ b₁]
  change U.topIso.hom c₀ = U.topIso.hom (↑(u⁻¹*w) : Γ(U.toScheme,⊤)) * U.topIso.hom c₁
  exact (congrArg (fun r : Γ(U.toScheme,⊤) => U.topIso.hom r) hRatio).trans (map_mul U.topIso.hom.hom _ _)

end EPI.ActualNativeAmbientHomCoefficientOverlap
