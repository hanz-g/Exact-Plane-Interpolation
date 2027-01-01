import EPIActualNativeFrameChangeUnit
import EPIActualClosedBoundaryOpenPullback
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Native global frames and scalar coefficients on the actual pullback
along an arbitrary scheme arrow. This keeps the two actual pullback
modules, not a geometric model or a flatness assumption. -/
noncomputable section
namespace EPI.ActualNativeGlobalFramePullbackCoefficient
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def trueNativeGlobalFrameCoefficient {X : Scheme.{u}} {A B : X.Modules}
    (m : A ⟶ B) (a : O X ≅ A) (b : O X ≅ B) : Γ(X,⊤) :=
  (O X).unitHomEquivTop (a.hom ≫ m ≫ b.inv)

def trueNativePulledGlobalFrame {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (a : O Y ≅ M) : O X ≅ (pullback f).obj M :=
  (pullbackUnitIso f).symm ≪≫ (pullback f).mapIso a

private theorem unit_scalar_value {X : Scheme.{u}} (r : Γ(X,⊤)) :
    (O X).unitHomEquivTop ((O X).globalSectionsSmul r) = r := by
  change ((O X).globalSectionsSmul r).app (⊤ : X.Opens) (1 : Γ(X,⊤)) = r
  exact (globalSectionsSmul_app_top_apply (O X) r (1 : Γ(X,⊤))).trans (mul_one r)

theorem actual_native_global_frame_coefficient_pullback
    {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : Y.Modules}
    (m : A ⟶ B) (a : O Y ≅ A) (b : O Y ≅ B) :
    trueNativeGlobalFrameCoefficient ((pullback f).map m)
      (trueNativePulledGlobalFrame f a) (trueNativePulledGlobalFrame f b) =
      f.appTop (trueNativeGlobalFrameCoefficient m a b) := by
  let P := pullback f
  let c := (pullbackUnitIso f).inv
  let r := trueNativeGlobalFrameCoefficient m a b
  let ap := trueNativePulledGlobalFrame f a
  let bp := trueNativePulledGlobalFrame f b
  have hm : a.hom ≫ m = (O Y).globalSectionsSmul r ≫ b.hom :=
    coefficient_comp_target_frame m a b
  have hc : c ≫ P.map ((O Y).globalSectionsSmul r) =
      (O X).globalSectionsSmul (f.appTop r) ≫ c := by
    rw [pullback_map_globalSectionsSmul]
    exact (globalSectionsSmul_naturality c (f.appTop r)).symm
  have hP : ap.hom ≫ P.map m = (O X).globalSectionsSmul (f.appTop r) ≫ bp.hom := by
    change (c ≫ P.map a.hom) ≫ P.map m =
      (O X).globalSectionsSmul (f.appTop r) ≫ c ≫ P.map b.hom
    rw [Category.assoc,← Functor.map_comp,hm,Functor.map_comp,← Category.assoc,hc,Category.assoc]
  have hEnd : ap.hom ≫ P.map m ≫ bp.inv =
      (O X).globalSectionsSmul (f.appTop r) := by
    rw [← Category.assoc,hP,Category.assoc,bp.hom_inv_id,Category.comp_id]
  change (O X).unitHomEquivTop (ap.hom ≫ P.map m ≫ bp.inv) = f.appTop r
  exact (congrArg (O X).unitHomEquivTop hEnd).trans (unit_scalar_value _)

theorem exists_actual_native_global_frame_coefficient_unit_ratio
    {X : Scheme.{u}} {A B : X.Modules} (a₀ a₁ : O X ≅ A) (b₀ b₁ : O X ≅ B) :
    ∃ u : (Γ(X,⊤))ˣ, ∀ m : A ⟶ B,
      trueNativeGlobalFrameCoefficient m a₀ b₀ =
        (↑u : Γ(X,⊤)) * trueNativeGlobalFrameCoefficient m a₁ b₁ := by
  obtain ⟨u,hu⟩ := actual_native_frame_change_is_unit a₀ a₁
  obtain ⟨w,hw⟩ := actual_native_frame_change_is_unit b₀ b₁
  refine ⟨w*u⁻¹,fun m => ?_⟩
  let c₀ := trueNativeGlobalFrameCoefficient m a₀ b₀
  let c₁ := trueNativeGlobalFrameCoefficient m a₁ b₁
  have h : c₀ * ↑u = ↑w * c₁ :=
    actual_frame_coefficient_cross_multiply m a₀ a₁ b₀ b₁ _ _ c₀ c₁ hu hw
      (coefficient_comp_target_frame m a₀ b₀) (coefficient_comp_target_frame m a₁ b₁)
  change c₀ = (↑(w*u⁻¹) : Γ(X,⊤))*c₁
  calc
    c₀ = (c₀ * ↑u) * (↑u⁻¹ : Γ(X,⊤)) := by rw [mul_assoc,u.mul_inv,mul_one]
    _ = (↑w * c₁) * (↑u⁻¹ : Γ(X,⊤)) :=
      congrArg (fun r : Γ(X,⊤) => r * ↑u⁻¹) h
    _ = _ := by rw [Units.val_mul]; ac_rfl

end EPI.ActualNativeGlobalFramePullbackCoefficient
