import EPIPaperISexticOriginalBinaryProjActualRegularLocus
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Local representatives of a fixed original generic germ glue, since
every nonempty overlap of the chosen opens contains the same generic point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProj_glue_regular_germ
    (r : (P K).functionField) (V : (P K).Opens) (hV : genericPoint (P K) ∈ V)
    (h : ∀ x ∈ V, r ∈ originalBinaryProjRegularSubring K x) :
    ∃ a : Γ(P K, V), (P K).presheaf.germ V (genericPoint (P K)) hV a = r := by
  classical
  let X := P K
  let η := genericPoint X
  choose O hx hη a ha using fun x : V =>
    (originalBinaryProjRegularSubring_mem_iff K x.val r).mp (h x.val x.property)
  let W (x : V) : X.Opens := O x ⊓ V
  let l (x : V) : W x ⟶ O x := homOfLE inf_le_left
  let j (x : V) : W x ⟶ V := homOfLE inf_le_right
  let s (x : V) : Γ(X, W x) := X.presheaf.map (l x).op (a x)
  let hW (x : V) : η ∈ W x := ⟨hη x, hV⟩
  have hs (x : V) : X.presheaf.germ (W x) η (hW x) (s x) = r :=
    (TopCat.Presheaf.germ_res_apply X.presheaf (l x) η (hW x) (a x)).trans (ha x)
  have hc : V ≤ ⨆ x : V, W x := by
    intro y hy
    let y' : V := ⟨y, hy⟩
    exact Opens.mem_iSup.mpr ⟨y', hx y', hy⟩
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    let hη' : η ∈ W x ⊓ W y := ⟨hW x, hW y⟩
    apply germ_injective_of_isIntegral X η hη'
    exact
      (TopCat.Presheaf.germ_res_apply X.presheaf (Opens.infLELeft (W x) (W y)) η hη' (s x)).trans
        ((hs x).trans ((hs y).symm.trans
          (TopCat.Presheaf.germ_res_apply X.presheaf (Opens.infLERight (W x) (W y)) η hη' (s y)).symm))
  let F : TopCat.Sheaf CommRingCat.{u} (X : TopCat.{u}) := X.sheaf
  let sF (x : V) : (F.obj.obj (op (W x))) := s x
  have hcompF : TopCat.Presheaf.IsCompatible F.obj W sF := by
    change TopCat.Presheaf.IsCompatible X.presheaf W s
    exact hcomp
  obtain ⟨bF, hbF, -⟩ := TopCat.Sheaf.existsUnique_gluing' F W V j hc sF hcompF
  let b : Γ(X, V) := bF
  have hb (x : V) : X.presheaf.map (j x).op b = s x := by
    change F.obj.map (j x).op bF = sF x
    exact hbF x
  let e : V := ⟨η, hV⟩
  refine ⟨b, (TopCat.Presheaf.germ_res_apply X.presheaf (j e) η (hW e) b).symm.trans ?_⟩
  exact (congrArg (fun z => X.presheaf.germ (W e) η (hW e) z) (hb e)).trans (hs e)

end EPIPaperISexticProj
