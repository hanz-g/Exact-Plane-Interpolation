import BiranIINativeTopJetTraceMotion
import BiranIISplit

/-! On the literal original ordered atSites spaces, the kernel of the
actual top-layer map is exactly the lower-degree jet kernel, including
the cutoff d=0. Consequently the actual trace codimension is the stated
jet length − tri(d) + lower kernel − upper cokernel; this connects the
general-gluing matching computation to the already checked native
geometric β_i and derived γ_i readbacks without a new rank premise. -/
namespace BiranII.NativeTopJetTraceDefects
open BiranII BiranII.NativeTopJetTraceMotion LinearMap Module
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {J : Type v}

def actual_topJetTrace_kernel_lower_equiv (n : J → ℕ) (p : J → k × k) (d : ℕ) :
    ker (topJetTrace n p d) ≃ₗ[k] ker (atSites n p d) where
  toFun c := by
    refine ⟨fun i => c.val.val i.castSucc,mem_ker.mpr ?_⟩
    have h := mem_ker.mp c.val.property
    have hTop : c.val.val (Fin.last d) = 0 := mem_ker.mp c.property
    rw [split_sites,coprod_apply,hTop,map_zero,add_zero] at h
    exact h
  invFun c := by
    let v : Lower k (d+1) := Fin.snoc (α := fun i : Fin (d+1) => Layer k i.val) c.val 0
    have hv : atSites n p (d+1) v = 0 := by
      rw [split_sites,coprod_apply]
      simp only [v,Fin.snoc_castSucc,Fin.snoc_last,map_zero,add_zero]
      exact mem_ker.mp c.property
    let z : ker (atSites n p (d+1)) := ⟨v,mem_ker.mpr hv⟩
    refine ⟨z,mem_ker.mpr ?_⟩
    change v (Fin.last d) = 0
    simp [v]
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change Fin.snoc (α := fun i : Fin (d+1) => Layer k i.val)
      (fun i => c.val.val i.castSucc) 0 j = c.val.val j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact (show c.val.val (Fin.last d) = 0 from mem_ker.mp c.property).symm
    · exact Fin.snoc_castSucc _ _ i
  right_inv c := by
    apply Subtype.ext
    funext i
    change Fin.snoc (α := fun j : Fin (d+1) => Layer k j.val) c.val 0 i.castSucc = c.val i
    exact Fin.snoc_castSucc _ _ i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem actual_topJetTrace_beta_dimension (n : J → ℕ) (p : J → k × k) (d : ℕ) :
    finrank k (ker (topJetTrace n p d)) = finrank k (ker (atSites n p d)) :=
  (actual_topJetTrace_kernel_lower_equiv n p d).finrank_eq

theorem actual_topJetTrace_signed_defect [Fintype J]
    (n : J → ℕ) (p : J → k × k) (d : ℕ) :
    (codim (range (topJetTrace n p d)) : ℤ) =
      (jetLength n : ℤ)-tri d+
        finrank k (ker (atSites n p d))-
        finrank k (Targets k n ⧸ range (atSites n p (d+1))) := by
  have hTrace := (topJetTrace n p d).finrank_range_add_finrank_ker
  rw [actual_topJetTrace_beta_dimension] at hTrace
  have hUpper := (atSites n p (d+1)).finrank_range_add_finrank_ker
  rw [lower_dimension,tri_step] at hUpper
  have hCoker := (range (atSites n p (d+1))).finrank_quotient_add_finrank
  rw [target_dimension] at hCoker
  have hS : finrank k (Layer k d) = d+1 := by simp [Layer]
  have hRange := (range (topJetTrace n p d)).finrank_le
  rw [hS] at hRange
  unfold codim
  rw [hS]
  omega
end
end BiranII.NativeTopJetTraceDefects
