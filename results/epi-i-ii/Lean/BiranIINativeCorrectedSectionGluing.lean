import EPINativeSectionNaturality
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.Abel

/-! Glue corrected local lifts on the exact original opens, after the
kernel cochain has been solved using the real affine frames. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace BiranII.NativeCorrectedSectionGluing
universe u v
set_option autoImplicit false
variable {X : Scheme.{u}} {A B C : X.Modules}

theorem actual_native_glue_corrected_section_lifts
    (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    {ι : Type v} (U : ι → X.Opens) (W : X.Opens) (j : ∀ i, U i ⟶ W)
    (hCov : W ≤ ⨆ i, U i) (s : Γ(C,W)) (t : ∀ i, Γ(B,U i))
    (ht : ∀ i, g.app (U i) (t i) = C.presheaf.map (j i).op s)
    (d : ∀ i, Γ(A,U i))
    (hd : ∀ i k, let V := U i ⊓ U k
      let l : V ⟶ U i := homOfLE inf_le_left
      let r : V ⟶ U k := homOfLE inf_le_right
      B.presheaf.map l.op (t i) - B.presheaf.map r.op (t k) =
        f.app V (A.presheaf.map l.op (d i) - A.presheaf.map r.op (d k))) :
    ∃ z : Γ(B,W), g.app W z = s := by
  let y (i : ι) : Γ(B,U i) := t i - f.app (U i) (d i)
  have hcompat : TopCat.Presheaf.IsCompatible B.presheaf U y := by
    intro i k
    let V : X.Opens := U i ⊓ U k
    let l : V ⟶ U i := homOfLE inf_le_left
    let r : V ⟶ U k := homOfLE inf_le_right
    change B.presheaf.map l.op (y i) = B.presheaf.map r.op (y k)
    apply sub_eq_zero.mp
    dsimp only [y]
    rw [map_sub,map_sub,← EPI.NativeSectionNaturality.app_restrict f l (d i),← EPI.NativeSectionNaturality.app_restrict f r (d k)]
    have he := hd i k
    change B.presheaf.map l.op (t i) - B.presheaf.map r.op (t k) =
      f.app V (A.presheaf.map l.op (d i) - A.presheaf.map r.op (d k)) at he
    rw [map_sub] at he
    calc
      _ = (B.presheaf.map l.op (t i) - B.presheaf.map r.op (t k)) -
          (f.app V (A.presheaf.map l.op (d i)) - f.app V (A.presheaf.map r.op (d k))) := by abel
      _ = 0 := sub_eq_zero.mpr he
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨B.presheaf,B.isSheaf⟩
  obtain ⟨z,hz,_⟩ : ∃! z : Γ(B,W), ∀ i, B.presheaf.map (j i).op z = y i :=
    F.existsUnique_gluing' U W j hCov y hcompat
  have hzero (i : ι) : g.app (U i) (f.app (U i) (d i)) = 0 := by
    have h := ConcreteCategory.congr_hom (congrArg (fun m : A ⟶ C => m.app (U i)) hfg) (d i)
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app] at h
    exact h
  refine ⟨z,?_⟩
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨C.presheaf,C.isSheaf⟩
  refine G.eq_of_locally_eq' U W j hCov _ _ (fun i => ?_)
  rw [← EPI.NativeSectionNaturality.app_restrict g (j i) z, hz i]
  change g.app (U i) (t i - f.app (U i) (d i)) = C.presheaf.map (j i).op s
  rw [map_sub,hzero i,sub_zero,ht i]

end BiranII.NativeCorrectedSectionGluing
