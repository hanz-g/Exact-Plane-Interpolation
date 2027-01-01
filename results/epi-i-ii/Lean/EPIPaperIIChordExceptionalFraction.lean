import BiranIITransport
import Mathlib.Logic.Equiv.Fintype
import EPIPaperIIChordOneException

/-! One tenth of the points may take the wider tolerance, in every degree. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! Distribute the exceptions injectively into the first slots of ten-point groups. -/
theorem ten_slots {b : ℕ} (hc : Fintype.card ι = b*10)
    (s : Finset ι) (hs : s.card ≤ b) :
    ∃ e : (Σ _ : Fin b, Fin 10) ≃ ι, ∀ i j, e ⟨i,j⟩ ∈ s → j = 0 := by
  classical
  let f : (Σ _ : Fin b, Fin 10) ≃ ι :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hc])
  obtain ⟨g⟩ : Nonempty (s ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let l : s → ι := fun x => f ⟨g x,0⟩
  have hl : Function.Injective l := by
    intro x y hxy
    exact g.injective (congrArg Sigma.fst (f.injective hxy))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair l Subtype.val hl Subtype.val_injective
  let e := f.trans σ
  refine ⟨e,?_⟩
  intro i j h
  let x : s := ⟨e ⟨i,j⟩,h⟩
  have he : e ⟨g x,0⟩ = e ⟨i,j⟩ := hσ x
  exact congrArg (fun z => z.2) (e.injective he).symm
end

section
/-! For each power of ten, one tenth of the orders may use the enlarged error. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

theorem sparse_powers (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper)
    {a : ℕ} (hc : Fintype.card ι = 10^(a+1))
    (hB : 500075 ≤ B) (n : ι → ℕ)
    (hh : ∀ i, |(n i:ℝ)-B| ≤ 0.0014*B)
    (hs : #{i | 0.00001*B < |(n i:ℝ)-B|} ≤ 10^a) : ExactAll n := by
  rw [pow_succ] at hc
  obtain ⟨e,he⟩ := ten_slots hc _ hs
  refine sparse_groups C E e n hB (fun i => ⟨0,hh _,?_⟩)
  intro j hj
  exact le_of_not_gt fun ht => hj (he i j (mem_filter.mpr ⟨mem_univ _,ht⟩))

theorem sparse_principal (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper)
    {a : ℕ} (hc : Fintype.card ι = 10^(a+1))
    (hB : 500075 ≤ B) (n : ι → ℕ)
    (hh : ∀ i, |(n i:ℝ)-B| ≤ 0.0014*B)
    (hs : #{i | 0.00001*B < |(n i:ℝ)-B|} ≤ 10^a) :
    principalGood fun p : ι → K × K => Function.Injective p ∧ ∀ d, planeExact n p d :=
  (sparse_powers C E hc hB n hh hs).open_set K
end

end
end BiranII.Chord
