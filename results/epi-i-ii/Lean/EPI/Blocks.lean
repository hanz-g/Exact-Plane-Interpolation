import BiranIIBlocks
import BiranIIActualGeneral
import EPI.CriticalTests

/-!
Paper II §3. On actual marked charts reduce the defect formula to subsets
of a block index set. The resulting upper bound works even with arbitrary
defects. In the critical case modular certificates discharge the inner
hypotheses and the corner inequalities give exactness on the chart.
-/
namespace EPI.Blocks
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι τ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq τ]

/-- The union of all blocks indexed by s. No surjectivity of b is needed. -/
def lift (b : ι → τ) (s : Finset τ) : Finset ι := Finset.univ.filter fun i => b i ∈ s

omit [DecidableEq ι] in
theorem mem_lift (b : ι → τ) (s : Finset τ) (i : ι) : i ∈ lift b s ↔ b i ∈ s := by
  simp [lift]

omit [DecidableEq ι] in
theorem lift_image (b : ι → τ) (J : Finset ι) (hw : wholeBlocks b J) :
    lift b (J.image b) = J := by
  ext i
  rw [mem_lift,Finset.mem_image]
  exact ⟨fun ⟨j,hj,e⟩ => hw j hj i e,fun hi => ⟨i,hi,rfl⟩⟩

omit [DecidableEq ι] [Fintype ι] in
theorem unique_max_value {F : Finset ι → ℤ} {u v : ℤ}
    (h : maximumAt F u) (g : maximumAt F v) : u = v := by
  obtain ⟨A,hA⟩ := h.2
  obtain ⟨B,hB⟩ := g.2
  exact le_antisymm (hA.ge.trans (g.1 A)) (hB.ge.trans (h.1 B))

/-- Every value is bounded by the value at an actual union of blocks.
The block cost is the signed combination a + β − γ. -/
theorem dominate {H : Finset ι → ℤ} {a β γ : ι → ℤ} (b : ι → τ)
    (hc : ∀ i j, b i = b j → a i + β i - γ i = a j + β j - γ j)
    (hh : ∀ A B, blockCount b A = blockCount b B → H A = H B)
    (hs : supermod H) : ∃ s : Finset τ, ∀ J,
      defects H a β γ J ≤ defects H a β γ (lift b s) := by
  let c := fun i => a i + β i - γ i
  obtain ⟨A,_,ha⟩ := Finset.exists_max_image Finset.univ (corner H c) Finset.univ_nonempty
  have h : maximumAt (corner H c) (corner H c A) :=
    ⟨fun J => ha J (Finset.mem_univ _),A,rfl⟩
  obtain ⟨B,hB,e⟩ := block_corner b hc hh hs h
  refine ⟨B.image b,fun J => ?_⟩
  have formula := defect_formula H (c := c) (a := a) (β := β) (γ := γ) (fun _ => rfl)
  rw [lift_image b B hB,formula,formula,e]
  exact add_le_add_right (h.1 J) _

theorem all_iff_lift {H : Finset ι → ℤ} {a β γ : ι → ℤ} (b : ι → τ)
    (hc : ∀ i j, b i = b j → a i + β i - γ i = a j + β j - γ j)
    (hh : ∀ A B, blockCount b A = blockCount b B → H A = H B)
    (hs : supermod H) (u : ℤ) :
    (∀ J, defects H a β γ J ≤ u) ↔
      ∀ s : Finset τ, defects H a β γ (lift b s) ≤ u := by
  obtain ⟨s,h⟩ := dominate b hc hh hs
  exact ⟨fun h t => h (lift b t),fun g J => (h J).trans (g s)⟩

theorem max_iff_lift {H : Finset ι → ℤ} {a β γ : ι → ℤ} (b : ι → τ)
    (hc : ∀ i j, b i = b j → a i + β i - γ i = a j + β j - γ j)
    (hh : ∀ A B, blockCount b A = blockCount b B → H A = H B)
    (hs : supermod H) (u : ℤ) :
    maximumAt (defects H a β γ) u ↔ maximumAt (fun s => defects H a β γ (lift b s)) u := by
  obtain ⟨s,h⟩ := dominate b hc hh hs
  constructor
  · rintro ⟨hu,J,hJ⟩
    exact ⟨fun t => hu (lift b t),s,le_antisymm (hu _) (hJ.ge.trans (h J))⟩
  · rintro ⟨hu,t,ht⟩
    exact ⟨(all_iff_lift b hc hh hs u).mpr hu,lift b t,ht⟩

end
end EPI.Blocks
