import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! Finite products and intersections of actual ideal sheaves agree when
their supports are pairwise disjoint. No pullback or flatness is used here. -/
open AlgebraicGeometry TopologicalSpace
open scoped BigOperators

namespace EPI.SchemeWeightedIdealProducts

universe u v

/-- On the actual scheme, disjoint supports imply that each affine pair of ideals
is comaximal; therefore the finite product is the finite intersection. -/
theorem prod_powers_eq_iInf_of_pairwise_disjoint_support
    {X : Scheme.{u}} {ι : Type v} [Fintype ι]
    (I : ι → X.IdealSheafData) (n : ι → ℕ)
    (h : Pairwise (fun i j => Disjoint (I i).support (I j).support)) :
    (∏ i, I i ^ n i) = ⨅ i, I i ^ n i := by
  classical
  let F : ι → X.IdealSheafData := fun i => I i ^ n i
  apply Scheme.IdealSheafData.ext
  funext U
  have hProd (s : Finset ι) : (∏ i ∈ s, F i).ideal U = ∏ i ∈ s, (F i).ideal U := by
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his]
      change (F i).ideal U * (∏ j ∈ s, F j).ideal U = _
      rw [ih]
  have hPair : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => IsCoprime ((F i).ideal U) ((F j).ideal U)) := by
    intro i _ j _ hij
    have hS : (I i ⊔ I j).support = ⊥ :=
      (Scheme.IdealSheafData.support_sup (I i) (I j)).trans
        (le_antisymm (disjoint_iff_inf_le.mp (h hij)) bot_le)
    have hTop : I i ⊔ I j = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff _).mp hS
    have hCoeff : (I i).ideal U ⊔ (I j).ideal U = ⊤ :=
      congrArg (fun A : X.IdealSheafData => A.ideal U) hTop
    change IsCoprime ((I i).ideal U ^ n i) ((I j).ideal U ^ n j)
    exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hCoeff)
  change (∏ i ∈ (Finset.univ : Finset ι), F i).ideal U = (⨅ i, F i).ideal U
  rw [hProd, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  exact (Ideal.prod_eq_iInf_of_pairwise_isCoprime hPair).trans (by
    simp only [Finset.mem_univ, iInf_pos])

end EPI.SchemeWeightedIdealProducts
