import EPI.PlaneBlocks
import EPI.GenericOrder

/-! Inactive blocks have zero cost in the critical case. Discard them
before testing the outer corners. -/
namespace EPI.Blocks
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  {J : ι → Type*} [∀ i, Fintype (J i)]
  (b : ι → τ) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (d : ℕ)

theorem face_anti {A B : Finset ι} (h : A ⊆ B) : faceDim k d B ≤ faceDim k d A := by
  apply Int.ofNat_le.mpr
  apply genericDim_anti
  intro i
  by_cases hm : i ∈ A
  · simp [raised,hm,h hm]
  · simp only [raised,hm,↓reduceIte]
    split <;> omega

def active : Finset τ :=
  (Finset.univ.filter fun i => tri (k i) < jetLength (n i)).image b

omit [DecidableEq ι] in
theorem mem_active (t : τ) :
    t ∈ active b k n ↔ ∃ i, tri (k i) < jetLength (n i) ∧ b i = t := by
  simp [active]

def bound (I : Finset ι) : ℤ :=
  max ((tri d : ℤ) - ∑ i, (jetLength (n i) : ℤ)) 0 +
    ∑ i ∈ Finset.univ \ I, ((jetLength (n i) : ℤ) - tri (k i))

theorem active_only (hk : ∀ i, critical (jetLength (n i)) (k i)) :
    TestCorners b k n d ↔ ∀ s ⊆ active b k n, faceDim k d (lift b s) ≤ bound k n d (lift b s) := by
  refine ⟨fun h s _ => h s,fun h s => ?_⟩
  let u := s ∩ active b k n
  have sub : lift b u ⊆ lift b s := fun i hi =>
    (mem_lift b s i).mpr (Finset.mem_inter.mp ((mem_lift b u i).mp hi)).1
  have he : bound k n d (lift b s) = bound k n d (lift b u) := by
    unfold bound
    apply congrArg (HAdd.hAdd (max ((tri d : ℤ) - ∑ i, (jetLength (n i) : ℤ)) 0))
    apply Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) sub)
    intro i hi hmiss
    have hs : b i ∈ s := (mem_lift b s i).mp (by
      by_contra hn
      exact hmiss (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩))
    have he : tri (k i) = jetLength (n i) := by
      by_contra hn
      have ha := (mem_active b k n (b i)).mpr ⟨i,lt_of_le_of_ne (hk i).1 hn,rfl⟩
      exact (Finset.mem_sdiff.mp hi).2 ((mem_lift b u i).mpr (Finset.mem_inter.mpr ⟨hs,ha⟩))
    rw [he,sub_self]
  exact ((face_anti k d sub).trans (h u Finset.inter_subset_right)).trans_eq he.symm

end
end EPI.Blocks
