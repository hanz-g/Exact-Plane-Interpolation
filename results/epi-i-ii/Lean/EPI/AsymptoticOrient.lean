import EPI.AsymptoticSorted

/-! Relabel by double transpositions only. All three real direction orders stay in their original slots. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

abbrev Four := Equiv.Perm (Fin 4)

def sw (a b c d : Fin 4) (e : Function.Involutive ![a,b,c,d]) : Four :=
  ⟨![a,b,c,d],![a,b,c,d],e,e⟩

def swapA := sw 2 3 0 1 (by intro i; fin_cases i <;> rfl)
def swapB := sw 1 0 3 2 (by intro i; fin_cases i <;> rfl)
def swapC := sw 3 2 1 0 (by intro i; fin_cases i <;> rfl)

def preserves (e : Four) : Prop :=
  ∀ x : Fin 4 → ℝ, hadamard (x ∘ e) = hadamard x

theorem invariant : preserves swapA ∧ preserves swapB ∧ preserves swapC := by
  refine ⟨?_,?_,?_⟩ <;> intro x <;> funext i <;> fin_cases i <;>
    simp [hadamard,swapA,swapB,swapC,sw] <;>
    first | ring1 | apply abs_eq_abs.mpr; first | left; ring1 | right; ring1

def oriented (y : Fin 4 → ℕ) : Prop :=
  y 2 + y 3 ≤ y 0 + y 1 ∧ y 1 + y 3 ≤ y 0 + y 2

theorem orient (y : Fin 4 → ℕ) : ∃ e, preserves e ∧ oriented (y ∘ e) := by
  by_cases a : y 2 + y 3 ≤ y 0 + y 1
  · by_cases b : y 1 + y 3 ≤ y 0 + y 2
    · exact ⟨Equiv.refl _,fun x => rfl,a,b⟩
    refine ⟨swapB,invariant.2.1,?_⟩
    simp [oriented,swapB,sw]
    omega
  by_cases b : y 1 + y 3 ≤ y 0 + y 2
  · refine ⟨swapA,invariant.1,?_⟩
    simp [oriented,swapA,sw]
    omega
  refine ⟨swapC,invariant.2.2,?_⟩
  simp [oriented,swapC,sw]
  omega

theorem diagram_of_oriented (y : Fin 4 → ℕ) (j : oriented y)
    (e : y 0 < y 1+y 2+y 3) : ∃ v : Diagram, v.w = y := by
  obtain ⟨v,h⟩ := Diagram.from_weights (y 0) (y 1) (y 2) (y 3)
    (decide (y 1 + y 2 ≤ y 0 + y 3)) j.1 j.2
    (by simp only [decide_eq_true_eq]; split <;> omega) (by omega)
  obtain ⟨u,r,t,k,_⟩ := h
  refine ⟨v,?_⟩
  funext i
  fin_cases i <;> simp [Diagram.w,weights,u,r,t,k]

end
end EPI.Quartet.Asymptotic
