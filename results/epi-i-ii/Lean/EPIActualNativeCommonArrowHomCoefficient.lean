import EPIActualNativeGlobalFramePullbackCoefficient

/-! Compare framed coefficients on two genuine chart arrows of
the same scheme and their literal common refinement. The common
arrow equation induces the pullback comparison on both modules
naturally, so a single unit ratio works for every global morphism. -/
noncomputable section
namespace EPI.ActualNativeGlobalFramePullbackCoefficient
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_global_frame_coefficient_transport_naturalIso
    {Y X : Scheme.{u}} {F G : Y.Modules ⥤ X.Modules} (e : F ≅ G)
    {A B : Y.Modules} (m : A ⟶ B)
    (a : O X ≅ F.obj A) (b : O X ≅ F.obj B) :
    trueNativeGlobalFrameCoefficient (G.map m) (a ≪≫ e.app A) (b ≪≫ e.app B) =
      trueNativeGlobalFrameCoefficient (F.map m) a b := by
  have hn : F.map m ≫ (e.app B).hom = (e.app A).hom ≫ G.map m :=
    e.hom.naturality m
  change (O X).unitHomEquivTop ((a.hom ≫ (e.app A).hom) ≫ G.map m ≫
    (e.app B).inv ≫ b.inv) =
      (O X).unitHomEquivTop (a.hom ≫ F.map m ≫ b.inv)
  apply congrArg (O X).unitHomEquivTop
  calc
    _ = a.hom ≫ ((e.app A).hom ≫ G.map m) ≫ (e.app B).inv ≫ b.inv :=
      (Category.assoc a.hom (e.app A).hom (G.map m ≫ (e.app B).inv ≫ b.inv)).trans
        (congrArg (fun k => a.hom ≫ k)
          (Category.assoc (e.app A).hom (G.map m) ((e.app B).inv ≫ b.inv))).symm
    _ = a.hom ≫ (F.map m ≫ (e.app B).hom) ≫ (e.app B).inv ≫ b.inv :=
      congrArg (fun k => a.hom ≫ k ≫ (e.app B).inv ≫ b.inv) hn.symm
    _ = _ :=
      (congrArg (fun k => a.hom ≫ k)
        (Category.assoc (F.map m) (e.app B).hom ((e.app B).inv ≫ b.inv))).trans
        (congrArg (fun k => a.hom ≫ F.map m ≫ k) ((e.app B).hom_inv_id_assoc b.inv))

theorem actual_native_Hom_coefficients_on_same_common_arrow_unit_ratio
    {Y X₀ X₁ Z : Scheme.{u}} (f₀ : X₀ ⟶ Y) (f₁ : X₁ ⟶ Y)
    (g₀ : Z ⟶ X₀) (g₁ : Z ⟶ X₁) (h : g₀ ≫ f₀ = g₁ ≫ f₁)
    {A B : Y.Modules}
    (a₀ : O X₀ ≅ (pullback f₀).obj A) (b₀ : O X₀ ≅ (pullback f₀).obj B)
    (a₁ : O X₁ ≅ (pullback f₁).obj A) (b₁ : O X₁ ≅ (pullback f₁).obj B) :
    ∃ u : (Γ(Z,⊤))ˣ, ∀ m : A ⟶ B,
      g₀.appTop (trueNativeGlobalFrameCoefficient ((pullback f₀).map m) a₀ b₀) =
        (↑u : Γ(Z,⊤)) * g₁.appTop (trueNativeGlobalFrameCoefficient ((pullback f₁).map m) a₁ b₁) := by
  let F₀ := pullback f₀ ⋙ pullback g₀
  let F₁ := pullback f₁ ⋙ pullback g₁
  let e : F₁ ≅ F₀ :=
    pullbackComp g₁ f₁ ≪≫ eqToIso (congrArg (fun f : Z ⟶ Y => Scheme.Modules.pullback f) h.symm) ≪≫
      (pullbackComp g₀ f₀).symm
  let a₀' := trueNativePulledGlobalFrame g₀ a₀
  let b₀' := trueNativePulledGlobalFrame g₀ b₀
  let a₁' := trueNativePulledGlobalFrame g₁ a₁
  let b₁' := trueNativePulledGlobalFrame g₁ b₁
  let a' : O Z ≅ F₀.obj A := a₁' ≪≫ e.app A
  let b' : O Z ≅ F₀.obj B := b₁' ≪≫ e.app B
  obtain ⟨u,hu⟩ := exists_actual_native_global_frame_coefficient_unit_ratio a₀' a' b₀' b'
  refine ⟨u,fun m => ?_⟩
  have he : trueNativeGlobalFrameCoefficient (F₀.map m) a' b' =
      trueNativeGlobalFrameCoefficient (F₁.map m) a₁' b₁' :=
    actual_native_global_frame_coefficient_transport_naturalIso e m a₁' b₁'
  have h₀ := actual_native_global_frame_coefficient_pullback g₀ ((pullback f₀).map m) a₀ b₀
  have h₁ := actual_native_global_frame_coefficient_pullback g₁ ((pullback f₁).map m) a₁ b₁
  exact h₀.symm.trans ((hu (F₀.map m)).trans
    (congrArg ((↑u : Γ(Z,⊤)) * ·) (he.trans h₁)))

end EPI.ActualNativeGlobalFramePullbackCoefficient
