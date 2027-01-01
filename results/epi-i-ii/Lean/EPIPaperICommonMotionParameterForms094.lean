import EPIPaperICommonMotionAtlasDifferential094
import EPIPaperICommonMotionDualComponents094
import EPIPaperICommonNestedInfinitesimal094
import EPIPaperICommonMotionGlobalSequence094

/-! I 2.6. Restriction of the actual total differential and the conormal parameter. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open EPI.ExtRow
open EPI.Incidence.NormalDirections.Nested
variable {Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Restriction and iteration of pulled back germs. -/
variable (j : X ⟶ Z) (g : Z ⟶ Y) {π : X ⟶ Y} (h : j ≫ g = π) (x : X)

/-- Lift a target germ through the morphism on the infinitesimal
total space. The equality keeps the chosen blowdown on the fibre. -/
def totalGerm : Y.presheaf.stalk (π x) →+* Z.presheaf.stalk (j x) := by
  subst π
  exact (g.stalkMap (j x)).hom

theorem totalGerm_restrict (s : Y.presheaf.stalk (π x)) :
    j.stalkMap x (totalGerm j g h x s) = π.stalkMap x s := by
  subst π
  obtain ⟨U,h,s,rfl⟩ := Y.presheaf.exists_germ_eq s
  refine (congrArg (j.stalkMap x) (g.germ_stalkMap_apply U (j x) h s)).trans ?_
  exact (j.germ_stalkMap_apply (g ⁻¹ᵁ U) x h (g.app U s)).trans
    ((j ≫ g).germ_stalkMap_apply U x h s).symm

theorem pullGerm_twice (M : Y.Modules) (s : M.presheaf.stalk ((j ≫ g) x)) :
    ((pullbackComp j g).inv.app M).stalkₗ x (pullGerm (j ≫ g) x M s) =
      pullGerm j x ((Scheme.Modules.pullback g).obj M) (pullGerm g (j x) M s) := by
  obtain ⟨U,h,s,rfl⟩ := M.presheaf.exists_germ_eq s
  let c := (pullbackComp j g).inv.app M
  refine (congrArg (c.stalkₗ x) (pullGerm_section (j ≫ g) x M U h s)).trans ?_
  refine (c.stalkₗ_germ _ x h ((j ≫ g).pullbackSections M U s)).trans ?_
  refine (congrArg _ (g.pullbackSections_comp M U j s)).trans ?_
  refine (pullGerm_section j x _ (g ⁻¹ᵁ U) h (g.pullbackSections M U s)).symm.trans ?_
  exact congrArg (pullGerm j x _) (pullGerm_section g (j x) M U h s).symm

theorem pullGerm_map {M N : Z.Modules} (m : M ⟶ N) (s : M.presheaf.stalk (j x)) :
    ((Scheme.Modules.pullback j).map m).stalkₗ x (pullGerm j x M s) =
      pullGerm j x N (m.stalkₗ (j x) s) := by
  obtain ⟨U,h,s,rfl⟩ := M.presheaf.exists_germ_eq s
  let c := (Scheme.Modules.pullback j).map m
  refine (congrArg (c.stalkₗ x) (pullGerm_section j x M U h s)).trans ?_
  refine (c.stalkₗ_germ _ x h (j.pullbackSections M U s)).trans ?_
  refine (congrArg _ (j.pullbackSections_naturality M U m s)).trans ?_
  refine (pullGerm_section j x N U h (m.app U s)).symm.trans ?_
  exact congrArg (pullGerm j x N) (m.stalkₗ_germ U (j x) h s).symm
end

section
/-! Paper I, Proposition 2.6. The true differential of the total blowdown. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] [Z.Over (Spec (.of K))]
  (j : X ⟶ Z) [j.IsOver (Spec (.of K))] (g : Z ⟶ Y) [g.IsOver (Spec (.of K))]
  {π : X ⟶ Y} [π.IsOver (Spec (.of K))] (h : j ≫ g = π)

/-- Differentiate the total blowdown and then restrict to the fibre. -/
def totalForms : baseForms K π ⟶ baseForms K j := by
  subst π
  exact (pullbackComp j g).inv.app (Y.relativeDifferentials K) ≫
    (Scheme.Modules.pullback j).map (cotangentMap K g)

theorem totalForms_comp :
    totalForms K j g h ≫ cotangentMap K j = cotangentMap K π := by
  subst π
  rw [cotangentMap_comp]
  exact Category.assoc _ _ _

omit [j.IsOver (Spec (.of K))] in
theorem totalForms_value (x : X) (w : Y.presheaf.stalk (π x)) :
    (totalForms K j g h).stalkₗ x (downForm K π x w) =
      downForm K j x (totalGerm j g h x w) := by
  subst π
  let a := (pullbackComp j g).inv.app (Y.relativeDifferentials K)
  let b := (Scheme.Modules.pullback j).map (cotangentMap K g)
  refine (LinearMap.congr_fun (Hom.stalkₗ_comp a b x) (downForm K (j ≫ g) x w)).trans ?_
  refine (congrArg (b.stalkₗ x) (pullGerm_twice j g x _ (infinitesimal (g (j x)) K w))).trans ?_
  refine (pullGerm_map j x (cotangentMap K g) (downForm K g (j x) w)).trans ?_
  exact congrArg (pullGerm j x _) (downForm_apply K g (j x) w)

variable [IsClosedImmersion j] [Smooth (X ↘ Spec (.of K))] (t : Parameter j)
  [(surface K j t).E.IsFinitePresentation]

theorem total_field_left :
    (ksExtension K (surface K j t)).i ≫ transposeMap (totalForms K j g h) =
      fieldMap K π := by
  change transposeMap (cotangentMap K j) ≫ _ = transposeMap (cotangentMap K π)
  exact (transpose_comp (totalForms K j g h) (cotangentMap K j)).symm.trans
    (congrArg transposeMap (totalForms_comp K j g h))
end

section
/-! Paper I, Proposition 2.6. The first arrow is differentiation of the parameter. -/
variable (j : X ⟶ Z) (t : Parameter j) (e : Γ(Z,⊤)) (a : Induced j e t)

def scalarGerm (z : Z) (s : Γ(Z,⊤)) : Z.presheaf.stalk z :=
  Z.presheaf.germ ⊤ z trivial s

include a
theorem induced_section :
    ∃ q : Γ(j.ker.sheaf,⊤), j.ker.sheafι.app ⊤ q = e ∧
      ((Scheme.Modules.pullback j).obj j.ker.sheaf).unitHomEquivTop t.hom =
        j.pullbackSections j.ker.sheaf ⊤ q := by
  obtain ⟨u,hu,ht⟩ := a
  refine ⟨j.ker.sheaf.unitHomEquivTop u,?_,?_⟩
  · refine (unitHomEquivTop_comp _ u j.ker.sheafι).symm.trans ?_
    refine (congrArg (unitLine Z).unitHomEquivTop hu).trans ?_
    exact (globalSectionsSmul_app_top_apply (unitLine Z) e (1 : Γ(Z,⊤))).trans (mul_one e)
  apply ((Scheme.Modules.pullback j).obj j.ker.sheaf).unitHomEquivTop.eq_symm_apply.mp
  rw [unitHomEquivTop_symm_pullbackSections,j.ker.sheaf.unitHomEquivTop.symm_apply_apply u]
  exact ht

theorem scalarGerm_zero [IsClosedImmersion j] (x : X) :
    j.stalkMap x (scalarGerm (j x) e) = 0 := by
  obtain ⟨q,hq,_⟩ := induced_section j t e a
  have h := j.mem_ker_sections_iff.mp (j.ker.sheafι_app_mem ⊤ q)
  rw [hq] at h
  refine (j.germ_stalkMap_apply ⊤ x trivial e).trans ?_
  rw [h,map_zero]

variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Z.Over (Spec (.of K))] [j.IsOver (Spec (.of K))]
  [IsClosedImmersion j] [Smooth (X ↘ Spec (.of K))]

theorem parameter_section :
    (surface K j t).i.app ⊤ (1 : Γ(X,⊤)) =
      j.pullbackSections (Z.relativeDifferentials K) ⊤ ((Z.universalDerivation K).d e) := by
  obtain ⟨q,hq,ht⟩ := induced_section j t e a
  change (baseForms K j).unitHomEquivTop (framed (raw K j) t).i = _
  rw [framed_i]
  refine (unitHomEquivTop_comp _ t.hom (raw K j).i).trans ?_
  refine (congrArg ((raw K j).i.app ⊤) ht).trans ?_
  exact (raw_equation K j ⊤ q).trans (congrArg (fun s : Γ(Z,⊤) =>
    j.pullbackSections (Z.relativeDifferentials K) ⊤ ((Z.universalDerivation K).d s)) hq)

theorem parameter_value (x : X) :
    (surface K j t).i.stalkₗ x (unitStalkLinearEquiv x 1) =
      downForm K j x (scalarGerm (j x) e) := by
  have u : unitStalkLinearEquiv x 1 =
      (unitLine X).presheaf.germ ⊤ x trivial (1 : Γ(X,⊤)) := by
    exact (unitStalkLinearEquiv x).eq_symm_apply.mp
      ((unitStalkLinearEquiv_symm_germ x ⊤ trivial 1).trans (map_one _)).symm
  refine (congrArg ((surface K j t).i.stalkₗ x) u).trans ?_
  refine ((surface K j t).i.stalkₗ_germ ⊤ x trivial (1 : Γ(X,⊤))).trans ?_
  refine (congrArg ((baseForms K j).presheaf.germ ⊤ x trivial)
    (parameter_section j t e a K)).trans ?_
  refine (pullGerm_section j x (Z.relativeDifferentials K) ⊤ trivial ((Z.universalDerivation K).d e)).symm.trans ?_
  exact congrArg (pullGerm j x (Z.relativeDifferentials K)) (infinitesimal_germ (j x) K ⊤ trivial e).symm
end

end
end EPI.Incidence.PlaneMotion
