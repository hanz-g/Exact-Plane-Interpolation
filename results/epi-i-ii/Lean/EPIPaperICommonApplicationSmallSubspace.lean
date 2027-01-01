import EPIPaperICommonFastIntersection

/-! The smaller of the available dimension and the required defect is the only size needed -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (L : Submodule K V) [Module.Finite K L] (e : ℤ)


theorem small_subspace (h : 0 ≤ e) :
    ∃ U : Submodule K V, U ≤ L ∧ (finrank K U:ℤ) = min (finrank K L:ℤ) e ∧
      Module.Finite K U := by
  let d := min (finrank K L) e.toNat
  have t : finrank K (Fin d → K) ≤ finrank K L := by
    rw [finrank_pi,Fintype.card_fin]
    exact min_le_left _ _
  obtain ⟨f,i⟩ := finrank_le_iff_exists_linearMap.mp t
  let u := L.subtype.comp f
  refine ⟨LinearMap.range u,?_,?_,Module.Finite.range u⟩
  · rintro _ ⟨x,rfl⟩
    exact (f x).property
  have hu : Function.Injective u := fun _ _ w => i (L.subtype_injective w)
  rw [LinearMap.finrank_range_of_inj hu,finrank_pi,Fintype.card_fin]
  unfold d
  omega

theorem test_small_subspace (U B : Submodule K V) (k : U ≤ L)
    (d : (finrank K U:ℤ) = min (finrank K L:ℤ) e) (t : Disjoint U B) :
    min (finrank K L:ℤ) e ≤ (finrank K (L.map B.mkQ):ℤ) := by
  have h : Disjoint U (LinearMap.ker B.mkQ) := by rwa [Submodule.ker_mkQ]
  have i : Function.Injective (B.mkQ.domRestrict U) := fun x y q =>
    Subtype.ext (LinearMap.disjoint_ker_iff_injOn.mp h x.property y.property q)
  have v : LinearMap.range (B.mkQ.domRestrict U) ≤ L.map B.mkQ := by
    rw [LinearMap.range_domRestrict]
    exact Submodule.map_mono k
  rw [← d,← LinearMap.finrank_range_of_inj i]
  exact_mod_cast Submodule.finrank_mono v

end
end EPI.Incidence.Coble.TwoWeights.Applications
