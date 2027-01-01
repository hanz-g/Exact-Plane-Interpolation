import EPI.BridgeFaithful

/-! Binary interpolation at the twenty-two distinct contacts and at their eleven distinct quotient values. In each list we also allow the endpoint at infinity. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

def extended {ι : Type} (g : ι → K) : Option ι → Fin 2 → K
  | none => ![0,1]
  | some i => ![1,g i]

theorem extended_sep {ι : Type} (g : ι → K) (j : Function.Injective g) :
    Separate (extended g) := by
  constructor
  · intro i
    cases i
    · exact ⟨1,one_ne_zero⟩
    exact ⟨0,one_ne_zero⟩
  intro i k h
  cases i <;> cases k <;> simp_all [extended,wedge,sub_eq_zero,j.eq_iff,ne_comm]

def parameters (x : Point K) (i : Fin 11) := quotient (contact x (i.castAdd 11))

theorem change_side (s : EPI.Incidence.value Marked.system x = 0) (o : Marked.Open x) (i : Fin 11) :
    parameters x i = quotient (contact x (i.natAdd 11)) := by
  rw [parameters,fiber_iff o s]
  exact Or.inr (by revert i;decide)

theorem parameter_inj (s : EPI.Incidence.value Marked.system x = 0) (o : Marked.Open x) :
    Function.Injective (parameters x) := by
  intro i j h
  rcases (fiber_iff o s _ _).mp h with b|b
  · exact Fin.ext (congrArg (@Fin.val 22) b)
  have k : ∀ u v : Fin 11, exchange (u.castAdd 11) ≠ v.castAdd 11 := by decide
  exact (k _ _ b).elim

theorem halves (i : Label) :
    (∃ j : Fin 11, i = j.castAdd 11) ∨ ∃ j : Fin 11, i = j.natAdd 11 := by
  revert i
  decide

theorem weighted_trace (l : P.IsHomogeneous m) (a : K) (b : a ≠ 0) :
    atPair a 1 (trace (axis K) (conic K) P) = a^m * atPair 1 (quotient a) P := by
  rw [value_trace,conic_value,axis_value,← pair_scale l]
  simp [quotient,sq,mul_div_cancel₀ _ b]

end
end EPI.Incidence.Coble.Bridge
