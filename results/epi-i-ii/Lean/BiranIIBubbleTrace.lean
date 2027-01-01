import BiranIIDefectBound
import BiranIISeamLift

/-! The restriction of the actual plane bubble system to its line at
infinity is projection onto its top layer, with no exactness required. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] (n : ι → ℕ) (p : ι → K × K) (k : ℕ)

abbrev bubbleSpace := ker ((atSites n p k).coprod (layerAt n p k))

def bubbleTrace : bubbleSpace n p k →ₗ[K] Layer K k :=
  topTrace (atSites n p k) (layerAt n p k)

def bubble_isom :
    (ker (atSites n p (k+1))) ≃ₗ[K] bubbleSpace n p k where
  toFun x := ⟨((fun i : Fin k => x.val i.castSucc),x.val (Fin.last k)),
    LinearMap.mem_ker.mpr ((split_sites n p x.val).symm.trans
      (LinearMap.mem_ker.mp x.property))⟩
  invFun z := ⟨Fin.snoc (α := fun i : Fin (k+1) => Layer K i.val) z.val.1 z.val.2,by
    rw [mem_ker,split_sites]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    exact mem_ker.mp z.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  right_inv z := by
    apply Subtype.ext
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trace_isom : (ker (bubbleTrace n p k)) ≃ₗ[K] ker (atSites n p k) where
  toFun z := ⟨z.val.val.1,by
    have hz : atSites n p k z.val.val.1 + layerAt n p k z.val.val.2 = 0 := mem_ker.mp z.val.property
    have he : z.val.val.2 = 0 := mem_ker.mp z.property
    rw [he,map_zero,add_zero] at hz
    exact mem_ker.mpr hz⟩
  invFun z := ⟨⟨(z.val,0),by
    rw [bubbleSpace,mem_ker,coprod_apply,map_zero,add_zero]
    exact mem_ker.mp z.property⟩,mem_ker.mpr rfl⟩
  left_inv x := by
    have hx : x.val.val.2 = 0 := mem_ker.mp x.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl hx.symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end BiranII
