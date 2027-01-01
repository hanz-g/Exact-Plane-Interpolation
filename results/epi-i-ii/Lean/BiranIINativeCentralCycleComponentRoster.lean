import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.ClosedCover

/-! Paper II Proposition 2.1: the actual reduced components of the
possibly nonreduced central curve and the nilpotent product of their
defining ideal sheaves. This is the finite annihilating roster for
the coherent filtration, not a supplied cycle decomposition. -/
namespace BiranII.NativeCentralCycleComponentRoster
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

def originalReducedComponentIdeal (X : Scheme.{u}) (i : irreducibleComponents X) :
    X.IdealSheafData :=
  vanishingIdeal ⟨i.val,isClosed_of_mem_irreducibleComponents i.val i.property⟩

/-- The original finite roster consists of every actual irreducible
component of the central curve, with its reduced integral structure.
The product of the component ideals is nilpotent on the original
possibly nonreduced curve. -/
theorem actual_native_central_cycle_component_roster
    (X : Scheme.{u}) [IsNoetherian X] (hDim : topologicalKrullDim X ≤ 1) :
    ∃ s : Finset (irreducibleComponents X),
      (∀ i, i ∈ s) ∧
      (∀ i : irreducibleComponents X,
        IsIntegral (originalReducedComponentIdeal X i).subscheme ∧
        topologicalKrullDim (originalReducedComponentIdeal X i).subscheme ≤ 1 ∧
        Set.range (originalReducedComponentIdeal X i).subschemeι = i.val) ∧
      ∃ N : ℕ, 0 < N ∧
        (∏ i ∈ s, originalReducedComponentIdeal X i) ^ N = ⊥ := by
  classical
  let _ : Fintype (irreducibleComponents X) :=
    (AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian (X := X)).fintype
  let s : Finset (irreducibleComponents X) := Finset.univ
  let P := originalReducedComponentIdeal X
  have hR (i : irreducibleComponents X) : Set.range (P i).subschemeι = i.val := by
    change Set.range (originalReducedComponentIdeal X i).subschemeι = i.val
    rw [range_subschemeι]
    exact coe_support_vanishingIdeal _
  have hSupp (t : Finset (irreducibleComponents X)) (i : irreducibleComponents X)
      (hi : i ∈ t) : (P i).support ≤ (∏ j ∈ t, P j).support := by
    induction t using Finset.induction_on with
    | empty => simp at hi
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, support_mul]
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact le_sup_left
      · exact (ih hit).trans le_sup_right
  have hCover : (∏ i ∈ s, P i).support = ⊤ := by
    apply top_unique
    intro x _
    let i : irreducibleComponents X :=
      ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
    have hx : x ∈ (P i).support := by
      change x ∈ (vanishingIdeal
        ⟨i.val,isClosed_of_mem_irreducibleComponents i.val i.property⟩).support
      rw [support_vanishingIdeal]
      exact mem_irreducibleComponent
    exact hSupp s i (Finset.mem_univ i) hx
  obtain ⟨n,hn⟩ := AlgebraicGeometry.Scheme.IdealSheafData.isNilpotent_of_support_eq_top (∏ i ∈ s, P i) hCover
  refine ⟨s,fun _ => Finset.mem_univ _,fun i => ?_,n+1,Nat.succ_pos n,?_⟩
  refine ⟨isIntegral_subscheme_vanishingIdeal i.property.1,?_,hR i⟩
  · exact (P i).subschemeι.isEmbedding.isInducing.topologicalKrullDim_le.trans hDim
  · change (∏ i ∈ s, P i) ^ (n+1) = ⊥
    rw [pow_succ,hn]
    exact bot_mul _

end
end BiranII.NativeCentralCycleComponentRoster
