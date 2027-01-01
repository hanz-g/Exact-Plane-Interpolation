import EPIPaperICommonApplicationOffBridge

/-! A closed cut on a two-component union, primitive on the union, of degree at most one on the old component and constant on the bridge, misses the bridge. Only one test point on each of two labelled arrows is used. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}
variable {W : Scheme.{u}} {l : X ⟶ Y} {w : W ⟶ Y}
    [IsClosedImmersion l] [IsClosedImmersion w] {I : Y.IdealSheafData}

omit [IsClosedImmersion l] [IsClosedImmersion w] in
theorem two_node_cut {v : X ⟶ B} {p : Bool → (S ⟶ X)} {r : Bool → (S ⟶ W)}
    (m : S) (same : v (p false m) = v (p true m)) (ne : p false m ≠ p true m)
    (labels : ∀ b, p b ≫ l = r b ≫ w)
    (h : l.ker ⊓ w.ker = ⊥) (n : I ≠ ⊥)
    (a : I.comap l ≠ ⊥ → IsIso ((I.comap l).subschemeι ≫ v))
    (c : I.comap w = ⊥ ∨ I.comap w = ⊤) :
    I.comap l ≠ ⊥ ∧ I.comap w = ⊤ ∧
      ∀ b, (I.comap l).comap (p b) = ⊤ := by
  have t (b : Bool) : (I.comap l).comap (p b) = (I.comap w).comap (r b) := by
    rw [← comap_comp,labels,comap_comp]
  have hb : I.comap w = ⊤ := by
    rcases c with c|c
    · have hl : I.comap l ≠ ⊥ := by
        intro k
        exact n (bot_unique ((le_inf ((le_ker_iff_comap_eq_bot _ _).mpr k)
          ((le_ker_iff_comap_eq_bot _ _).mpr c)).trans h.le))
      let D := I.comap l
      have : IsIso (D.subschemeι ≫ v) := a hl
      have y (b : Bool) : D ≤ (p b).ker := by
        rw [le_ker_iff_comap_eq_bot,t b,c,comap_bot]
      let f (b : Bool) := IsClosedImmersion.lift D.subschemeι (p b)
        (D.ker_subschemeι.le.trans (y b))
      have d (b : Bool) : f b ≫ D.subschemeι = p b := IsClosedImmersion.lift_fac _ _ _
      have u : f false m = f true m := by
        apply (D.subschemeι ≫ v).isClosedEmbedding.injective
        change v ((f false ≫ D.subschemeι) m) = v ((f true ≫ D.subschemeι) m)
        rw [d,d,same]
      apply (ne _).elim
      rw [← d false,← d true]
      exact congrArg D.subschemeι u
    · exact c
  have top (b : Bool) : (I.comap l).comap (p b) = ⊤ := by rw [t b,hb,comap_top]
  refine ⟨fun q => ?_,hb,top⟩
  have z := top false
  rw [q,comap_bot] at z
  have empty := (Scheme.Hom.ker_eq_top_iff_isEmpty (𝟙 S)).mp
    (top_unique (z.symm.le.trans bot_le))
  exact empty.false m

end
end EPI.Incidence.Coble.TwoWeights.Applications
