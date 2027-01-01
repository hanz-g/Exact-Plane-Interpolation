import BiranIIDefects
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic

/-! The block reduction of Corollary 3.2, also for defective bubbles. -/
namespace BiranII
open Module LinearMap
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def supermod (H : Finset ι → ℤ) : Prop :=
  ∀ A B, H A + H B ≤ H (A ∪ B) + H (A ∩ B)

theorem outer_supermod {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    (r : ∀ i, V →ₗ[K] S i) :
    supermod (outerCount r) := by
  intro A B
  have eq : zerosOn r (A ∪ B) = zerosOn r A ⊓ zerosOn r B := by
    ext x
    simp only [zerosOn, mem_common, Finset.mem_union, Submodule.mem_inf]
    constructor
    · intro h
      exact ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩
    · rintro ⟨f,g⟩ i (hi|hi)
      · exact f i hi
      · exact g i hi
  have incl {I J} (h : I ⊆ J) : zerosOn r J ≤ zerosOn r I := by
    intro x hx
    simp only [zerosOn, mem_common] at hx ⊢
    exact fun i hi => hx i (h hi)
  have ub : zerosOn r A ⊔ zerosOn r B ≤ zerosOn r (A ∩ B) :=
    sup_le (incl Finset.inter_subset_left) (incl Finset.inter_subset_right)
  have hum := Submodule.finrank_mono ub
  have e := Submodule.finrank_sup_add_finrank_inf_eq (zerosOn r A) (zerosOn r B)
  unfold outerCount
  rw [eq]
  omega

variable [Fintype ι]

theorem corner_supermod {H : Finset ι → ℤ} (hs : supermod H) (c : ι → ℤ) :
    supermod (corner H c) := by
  intro A B
  have h := hs A B
  have e := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := c)
  simp only [corner_formula]
  omega

/-- The greatest maximizing subset contains every maximizing subset. -/
theorem greatest_max {F : Finset ι → ℤ} {u : ℤ}
    (hs : supermod F) (h : maximumAt F u) :
    ∃ J, F J = u ∧ ∀ A, F A = u → A ⊆ J := by
  obtain ⟨ub,K,hK⟩ := h
  let M := Finset.univ.powerset.filter (fun A : Finset ι => F A = u)
  have mem (A : Finset ι) : A ∈ M ↔ F A = u := by
    simp [M]
  obtain ⟨J,hJ,mx⟩ := Finset.exists_max_image M Finset.card ⟨K,(mem K).mpr hK⟩
  have v := (mem J).mp hJ
  refine ⟨J,v,?_⟩
  intro A hA
  have b := hs J A
  have ub₁ := ub (J ∪ A)
  have ub₂ := ub (J ∩ A)
  have e : F (J ∪ A) = u := by omega
  have he : J = J ∪ A := Finset.eq_of_subset_of_card_le Finset.subset_union_left
    (mx _ ((mem _).mpr e))
  exact (he.symm ▸ Finset.subset_union_right : A ⊆ J)

variable {τ : Type*} [DecidableEq τ]

def blockCount (block : ι → τ) (J : Finset ι) (t : τ) : ℕ :=
  (J.filter fun i => block i = t).card

def wholeBlocks (block : ι → τ) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ j, block i = block j → j ∈ J

omit [DecidableEq ι] [Fintype ι] in
theorem relabel_count (block : ι → τ) (σ : Equiv.Perm ι)
    (h : ∀ i, block (σ i) = block i) (J : Finset ι) :
    blockCount block (J.map σ.toEmbedding) = blockCount block J := by
  funext t
  unfold blockCount
  rw [Finset.filter_map, Finset.card_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, h]

theorem block_corner {H : Finset ι → ℤ} {c : ι → ℤ} {u : ℤ}
    (block : ι → τ) (hc : ∀ i j, block i = block j → c i = c j)
    (hh : ∀ A B, blockCount block A = blockCount block B → H A = H B)
    (hs : supermod H) (h : maximumAt (corner H c) u) :
    ∃ J, wholeBlocks block J ∧ corner H c J = u := by
  obtain ⟨J,e,g⟩ := greatest_max (corner_supermod hs c) h
  refine ⟨J,?_,e⟩
  intro i hi j hij
  let σ := Equiv.swap i j
  have b (x : ι) : block (σ x) = block x := by
    unfold σ
    by_cases h₁ : x = i
    · rw [h₁, Equiv.swap_apply_left, hij]
    by_cases h₂ : x = j
    · rw [h₂, Equiv.swap_apply_right, hij]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have f : corner H c (J.map σ.toEmbedding) = u := by
    rw [← e, corner_formula, corner_formula, hh _ _ (relabel_count block σ b J),
      Finset.sum_map]
    have a : (∑ x ∈ J, c (σ.toEmbedding x)) = ∑ x ∈ J, c x :=
      Finset.sum_congr rfl fun x _ => hc _ _ (b x)
    rw [a]
  apply g _ f
  exact Finset.mem_map.mpr ⟨i,hi,Equiv.swap_apply_left i j⟩

end
end BiranII
