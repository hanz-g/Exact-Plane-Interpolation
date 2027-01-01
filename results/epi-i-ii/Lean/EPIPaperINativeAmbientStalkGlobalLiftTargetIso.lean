import EPIPaperIActualInitialWeightTwistedFiniteAmbientWeightLift

/-! Exact native target-isomorphism transport of the two predicates
in the original ambient-stalk finite weight argument. Neither
the equivalence between stalk membership and global membership nor
any generic vanishing is assumed here. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

theorem actual_native_ambient_stalk_global_lift_target_iso
    {A M T : X.Modules} (f : M ⟶ A) (E : A ≅ T)
    (p : M ⟶ T) (hcomp : f ≫ E.hom = p) (η : X) (z : Γ(T,⊤)) :
    let z₀ : Γ(A,⊤) := Scheme.Modules.Hom.app E.inv ⊤ z
    ((∃ y : M.presheaf.stalk η,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map p.mapPresheaf y =
          T.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      (∃ y : M.presheaf.stalk η,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat η).map f.mapPresheaf y =
          A.presheaf.germ ⊤ η (Opens.mem_top η) z₀)) ∧
    ((∃! y : Γ(M,⊤), Scheme.Modules.Hom.app p ⊤ y = z) ↔
      ∃! y : Γ(M,⊤), Scheme.Modules.Hom.app f ⊤ y = z₀) := by
  let z₀ : Γ(A,⊤) := Scheme.Modules.Hom.app E.inv ⊤ z
  let St : X.Modules ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} η
  let sf : M.presheaf.stalk η → A.presheaf.stalk η := fun y => St.map f y
  let sp : M.presheaf.stalk η → T.presheaf.stalk η := fun y => St.map p y
  let se : A.presheaf.stalk η → T.presheaf.stalk η := fun y => St.map E.hom y
  have hscomp (y : M.presheaf.stalk η) : se (sf y) = sp y :=
    ConcreteCategory.congr_hom ((St.map_comp f E.hom).symm.trans
      (congrArg (fun a : M ⟶ T => St.map a) hcomp)) y
  have hse : Function.Injective se :=
    (ConcreteCategory.bijective_of_isIso (St.map E.hom)).injective
  have hE : Function.Injective (Scheme.Modules.Hom.app E.hom ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((sectionsFunctor (⊤ : X.Opens)).map E.hom)).injective
  have hp (y : Γ(M,⊤)) : Scheme.Modules.Hom.app p ⊤ y =
      Scheme.Modules.Hom.app E.hom ⊤ (Scheme.Modules.Hom.app f ⊤ y) :=
    congrArg (fun a : M ⟶ T => Scheme.Modules.Hom.app a ⊤ y) hcomp.symm
  have hz₀ : Scheme.Modules.Hom.app E.hom ⊤ z₀ = z :=
    congrArg (fun a : T ⟶ T => Scheme.Modules.Hom.app a ⊤ z) E.inv_hom_id
  have hgr : se (A.presheaf.germ ⊤ η (Opens.mem_top η) z₀) =
      T.presheaf.germ ⊤ η (Opens.mem_top η) z :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ η (Opens.mem_top η) E.hom.mapPresheaf z₀).trans
      (congrArg (T.presheaf.germ ⊤ η (Opens.mem_top η)) hz₀)
  change ((∃ y : M.presheaf.stalk η, sp y = T.presheaf.germ ⊤ η (Opens.mem_top η) z) ↔
      ∃ y : M.presheaf.stalk η, sf y = A.presheaf.germ ⊤ η (Opens.mem_top η) z₀) ∧
    ((∃! y : Γ(M,⊤), Scheme.Modules.Hom.app p ⊤ y = z) ↔
      ∃! y : Γ(M,⊤), Scheme.Modules.Hom.app f ⊤ y = z₀)
  constructor
  · constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,hse ((hscomp y).trans (hy.trans hgr.symm))⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(hscomp y).symm.trans ((congrArg se hy).trans hgr)⟩
  · have hiff (y : Γ(M,⊤)) : Scheme.Modules.Hom.app p ⊤ y = z ↔
        Scheme.Modules.Hom.app f ⊤ y = z₀ := by
      constructor
      · intro hy
        exact hE ((hp y).symm.trans (hy.trans hz₀.symm))
      · intro hy
        exact (hp y).trans ((congrArg (Scheme.Modules.Hom.app E.hom ⊤) hy).trans hz₀)
    constructor
    · rintro ⟨y,hy,huniq⟩
      exact ⟨y,(hiff y).mp hy,fun y' hy' => huniq y' ((hiff y').mpr hy')⟩
    · rintro ⟨y,hy,huniq⟩
      exact ⟨y,(hiff y).mpr hy,fun y' hy' => huniq y' ((hiff y').mp hy')⟩

end
end EPIPaperI.ActualInitialWeightIdeals
