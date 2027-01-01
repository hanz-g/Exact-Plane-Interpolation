import EPI.MomentEnds

/-! Two tests from one specialization. Increasing the scalar degree by one translates every ordered capacity by minus one. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

def Interlaces (a : ℕ) (R T : ℕ → ℤ) : Prop :=
  ∀ i : Fin a, ordered a R i ≤ ordered a T i ∧ ordered a T i ≤ ordered a R i + 1

theorem ordered_shift {S T : ℕ → ℤ} (u : ∀ i, i < a → S i = T i-1) (i : Fin a) :
    ordered a S i = ordered a T i-1 := by
  have v (p : ℤ) : p ≤ ordered a S i ↔ p+1 ≤ ordered a T i := by
    rw [ordered_iff,ordered_iff]
    have e : above S 0 a p = above T 0 a (p+1) := by
      unfold above
      refine congrArg card (filter_congr fun j h => ?_)
      rw [u j (mem_Ico.mp h).2]
      omega
    rw [e]
  have := (v (ordered a S i)).mp le_rfl
  have := (v (ordered a T i-1)).mpr (by omega)
  omega

theorem interlaces_iff {S T : ℕ → ℤ} (u : ∀ i, i < a → S i = T i-1) :
    Interlaces a R T ↔ Dominates a R T ∧ Dominates a S R := by
  rw [dominance_iff_sorted,dominance_iff_sorted,Interlaces]
  simp only [ordered_shift u,sub_le_iff_le_add,forall_and]

theorem shift_level (a : ℕ) (e : ℤ) (L : ℕ → ℤ) (q : ℕ → ℕ) (i : ℕ) :
    level a (e+1) L q i = level a e L q i-1 := by
  unfold level capacity
  ring

variable [CharZero K]

theorem Chain.two_tests (g : Chain a L D) (w : Nested a q) (r : Decreasing a R)
    (b : Interlaces a R (level a e L q)) :
    Function.Injective (taylorJets a e L R D q) ∧
      Function.Surjective (taylorJets a (e+1) L R D q) := by
  obtain ⟨x,y⟩ := (interlaces_iff (fun i _ => shift_level a e L q i)).mp b
  exact ⟨g.lower w r x,g.upper w r y⟩

theorem all_ends {I : Type*} [Fintype I] {P : I → ℕ → ℤ} {b : I → K}
    (u : ∀ i, b i ≠ 0) (g : ∀ i j k, j ≤ k → k < a → P i j ≤ P i k)
    (w : Nested a q) (r : Decreasing a R) (h : Interlaces a R (level a e (total P) q)) :
    Function.Injective (taylorJets a e (total P) R (clear a P b) q) ∧
    Function.Surjective (taylorJets a (e+1) (total P) R (clear a P b) q) :=
  (clear_chain u g).two_tests w r h

end
end EPI.Moment.Line
