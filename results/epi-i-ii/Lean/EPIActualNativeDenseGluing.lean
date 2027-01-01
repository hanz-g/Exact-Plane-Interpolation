import EPIActualNativeDenseFrame

/-! A genuine native module of rank one glues sections on an actual cover when they agree on one
dense open. Only the restriction injectivity on an integral scheme is used to compare overlaps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPI.ActualOpenDualFrame EPI.ActualNativeDenseFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeDenseGluing
universe u w
variable {X : Scheme.{u}} {ι : Type w}

private theorem res_comp (M : X.Modules) {V W U : X.Opens}
    (j : V ⟶ W) (i : W ⟶ U) (k : V ⟶ U) (s : Γ(M,U)) :
    M.presheaf.map j.op (M.presheaf.map i.op s) = M.presheaf.map k.op s :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp i.op j.op) s).symm.trans
    (congrArg (fun f : V ⟶ U => M.presheaf.map f.op s) (Subsingleton.elim (j ≫ i) k))

/-- Local numerators agreeing on the fixed dense open glue to a
global numerator with the same exact restriction. -/
theorem exists_global_of_agreeing_on_dense_open [IsIntegral X] (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (D : X.Opens) (hD : (D : Set X).Nonempty)
    (U : ι → X.Opens) (hCov : (⊤ : X.Opens) ≤ ⨆ i, U i)
    (s : Γ(M,D)) (a : ∀ i, Γ(M,U i))
    (ha : ∀ i,
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ D ≤ U i)).op (a i) =
        M.presheaf.map (homOfLE (inf_le_right : U i ⊓ D ≤ D)).op s) :
    ∃ t : Γ(M,⊤), M.presheaf.map D.leTop.op t = s := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  let l (i : ι) : U i ⟶ ⊤ := (U i).leTop
  obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' U ⊤ l hCov a (fun i j => by
    let W := U i ⊓ U j
    let E := W ⊓ D
    let g : E ⟶ W := homOfLE inf_le_left
    let f : E ⟶ D := homOfLE inf_le_right
    have read (k : ι) (hk : W ≤ U k) :
        M.presheaf.map g.op (M.presheaf.map (homOfLE hk).op (a k)) = M.presheaf.map f.op s := by
      let m : E ⟶ U k ⊓ D := homOfLE (inf_le_inf_right D hk)
      let n : U k ⊓ D ⟶ U k := homOfLE inf_le_left
      let o : U k ⊓ D ⟶ D := homOfLE inf_le_right
      let p : E ⟶ U k := homOfLE (inf_le_left.trans hk)
      exact (res_comp M g (homOfLE hk) p (a k)).trans
        ((res_comp M m n p (a k)).symm.trans
          ((congrArg (M.presheaf.map m.op).hom (ha k)).trans (res_comp M m o f s)))
    exact restriction_injective_to_dense_open M hM D W hD
      ((read i inf_le_left).trans (read j inf_le_right).symm))
  refine ⟨t,?_⟩
  let V (i : ι) := U i ⊓ D
  let g (i : ι) : V i ⟶ D := homOfLE inf_le_right
  have hDCov : D ≤ ⨆ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hCov (Opens.mem_top x))
    exact Opens.mem_iSup.mpr ⟨i,⟨hi,hx⟩⟩
  refine F.eq_of_locally_eq' V D g hDCov _ _ (fun i => ?_)
  let j : V i ⟶ U i := homOfLE inf_le_left
  let p : V i ⟶ ⊤ := (V i).leTop
  exact (res_comp M (g i) D.leTop p t).trans
    ((res_comp M j (l i) p t).symm.trans
      ((congrArg (M.presheaf.map j.op).hom (ht i)).trans (ha i)))

end EPI.ActualNativeDenseGluing
