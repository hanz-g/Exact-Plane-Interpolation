import EPI.GenericDim
import EPI.BlockGluing

/-! A permutation realizing equality of block counts, and its consequence
for the plane's actual generic outer dimensions. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  (b : ι → τ) (k : ι → ℕ)

def color (I : Finset ι) (i : ι) : τ × Bool := (b i,decide (i ∈ I))
def raised (I : Finset ι) (i : ι) : ℕ := if i ∈ I then k i + 1 else k i

theorem fiber_inside (I : Finset ι) (t : τ) :
    Fintype.card {i // color b I i = (t,true)} = blockCount b I t := by
  rw [Fintype.card_subtype,blockCount]
  congr 1
  ext i
  simp [color,and_comm]

theorem fiber_outside (I : Finset ι) (t : τ) :
    Fintype.card {i // color b I i = (t,false)} =
      (Finset.univ.filter fun i => b i = t).card - blockCount b I t := by
  have sub : (I.filter fun i => b i = t) ⊆ Finset.univ.filter fun i => b i = t :=
    Finset.filter_subset_filter _ (Finset.subset_univ I)
  rw [Fintype.card_subtype,blockCount,← Finset.card_sdiff_of_subset sub]
  congr 1
  ext i
  by_cases h : b i = t <;> simp [color,h]

theorem perm_of_count {I J : Finset ι} (he : blockCount b I = blockCount b J) :
    ∃ e : Equiv.Perm ι, (∀ i, b (e i) = b i) ∧ (∀ i, e i ∈ J ↔ i ∈ I) := by
  have eq (z : τ × Bool) :
      Fintype.card {i // color b I i = z} = Fintype.card {i // color b J i = z} := by
    rcases z with ⟨t,_|_⟩
    · rw [fiber_outside,fiber_outside,he]
    · rw [fiber_inside,fiber_inside,he]
  let f := fun z => Fintype.equivOfCardEq (eq z)
  let e := Equiv.ofFiberEquiv f
  have ec (i) : color b J (e i) = color b I i := Equiv.ofFiberEquiv_map f i
  refine ⟨e,fun i => congrArg Prod.fst (ec i),fun i => ?_⟩
  have h : decide (e i ∈ J) = decide (i ∈ I) := congrArg Prod.snd (ec i)
  simpa using h

def faceDim (d : ℕ) (I : Finset ι) : ℤ := genericDim (raised k I) d

theorem face_symmetry (hk : ∀ i j, b i = b j → k i = k j) (d : ℕ)
    (I J : Finset ι) (he : blockCount b I = blockCount b J) :
    faceDim k d I = faceDim k d J := by
  obtain ⟨e,hb,hm⟩ := perm_of_count b he
  have hr : raised k I = raised k J ∘ e := by
    funext i
    simp only [raised,Function.comp_apply,hm,hk _ _ (hb i)]
  rw [faceDim,faceDim,hr,genericDim_rename]

end
end EPI.Blocks
