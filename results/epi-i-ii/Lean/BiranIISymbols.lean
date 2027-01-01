import BiranIICompare
import BiranIIInterpolation

/-! For a tangent configuration the preceding-row space is the actual
    jet image in strict degree <k. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] (n : ι → ℕ) (p : ι → K × K)

theorem previous_sites (k : ℕ) :
    previous (layerAt n p) k = range (atSites n p k) := by
  induction k with
  | zero =>
    rw [previous,eq_comm,range_eq_bot]
    exact LinearMap.ext fun c => by rw [site_sum]; simp
  | succ k ih =>
    rw [previous,ih]
    apply le_antisymm
    · intro z hz
      obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
      refine ⟨Fin.snoc (α := fun i : Fin (k+1) => Layer K i.val) x y, ?_⟩
      rw [split_sites,coprod_apply]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · rintro _ ⟨x,rfl⟩
      rw [split_sites,coprod_apply]
      exact Submodule.mem_sup.mpr ⟨_,mem_range_self _ _,_,mem_range_self _ _,rfl⟩

theorem previous_size (k : ℕ) :
    finrank K (previous (layerAt n p) k) + planeDim n p k = tri k := by
  rw [previous_sites,planeDim,(atSites n p k).finrank_range_add_finrank_ker,lower_dimension]

end
end BiranII
