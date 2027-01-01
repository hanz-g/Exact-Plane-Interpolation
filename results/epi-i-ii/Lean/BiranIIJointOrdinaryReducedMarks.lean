import BiranIIJointOrdinarySmoothPoint

/-! The reduced finite centre equals the product of its rational point ideals, including for no marks. -/
namespace BiranII.JointOrdinary
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable {ι : Type w} [Fintype ι]
variable (π : Y ⟶ Spec (.of k)) [IsSeparated π]
variable (p : ι → (Spec (.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
variable (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))

include hp inj

theorem marked_product :
    (⨅ i, (p i).ker) = ∏ i, (p i).ker := by
  have _ (i : ι) := (p i).isClosedImmersion_of_comp_eq_id (hp i)
  have g : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => Disjoint (p i).ker.support (p j).ker.support) := by
    intro i _ j _ nij
    suffices d : Disjoint (↑(p i).ker.support : Set Y) (↑(p j).ker.support : Set Y) from
      fun _ a b z hz => (Set.disjoint_left.mp d (a hz) (b hz)).elim
    rw [Scheme.Hom.support_ker,Scheme.Hom.support_ker,
      (p i).isClosedEmbedding.isClosed_range.closure_eq,
      (p j).isClosedEmbedding.isClosed_range.closure_eq]
    rw [Set.disjoint_left]
    rintro z ⟨x,hx⟩ ⟨y,hy⟩
    exact nij (inj (by
      dsimp
      rw [Subsingleton.elim (⊥ : PrimeSpectrum k) x,hx,
        Subsingleton.elim x y,hy]))
  symm
  simpa only [Finset.mem_univ,iInf_pos] using
    prod_eq_iInf_of_pairwise_disjoint_support (I:=fun i => (p i).ker) g

theorem marked_support :
    (↑(⨅ i, (p i).ker).support : Set Y) = ⋃ i, Set.range (p i) := by
  have _ (i : ι) := (p i).isClosedImmersion_of_comp_eq_id (hp i)
  rw [marked_product π p hp inj,coe_support_prod]
  exact Set.iUnion_congr fun i =>
    ((p i).support_ker).trans (p i).isClosedEmbedding.isClosed_range.closure_eq

end
end BiranII.JointOrdinary
