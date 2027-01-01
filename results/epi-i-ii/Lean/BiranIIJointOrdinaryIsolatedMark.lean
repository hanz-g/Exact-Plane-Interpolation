import BiranIIJointOrdinaryReducedMarks

/-! On any chart avoiding the other marks the actual centre restricts to one point. -/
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

theorem restricted_centre (i : ι) (v : X ⟶ Y)
    (avoid : ∀ j, j ≠ i → Disjoint (Set.range v) (Set.range (p j))) :
    (⨅ j, (p j).ker).comap v = (p i).ker.comap v := by
  classical
  rw [marked_product π p hp inj,comap_prod]
  refine Finset.prod_eq_single_of_mem i (Finset.mem_univ i) ?_
  intro j _ ne
  have _ := (p j).isClosedImmersion_of_comp_eq_id (hp j)
  rw [one_eq_top,comap_eq_top_iff]
  apply top_le_iff.mp
  intro x _
  change v x ∉ (↑(p j).ker.support : Set Y)
  rw [Scheme.Hom.support_ker,(p j).isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_left.mp (avoid j ne) ⟨x,rfl⟩

theorem smooth_isolated [SmoothOfRelativeDimension 2 π] (i : ι)
    (v : X ⟶ Y) [IsOpenImmersion v]
    (avoid : ∀ j, j ≠ i → Disjoint (Set.range v) (Set.range (p j))) :
    let I := ⨅ j, (p j).ker
    SmoothOfRelativeDimension 2 (I.blowupMap v ≫ I.blowupToBase ≫ π) := by
  dsimp only
  rw [blowupMap_blowupToBase_assoc,restricted_centre π p hp inj i v avoid,
    ← blowupMap_blowupToBase_assoc]
  have _ := smooth_point π (p i) (hp i)
  exact inferInstanceAs (SmoothOfRelativeDimension (0+2) ((p i).ker.blowupMap v ≫
    (p i).ker.blowupToBase ≫ π))

end
end BiranII.JointOrdinary
