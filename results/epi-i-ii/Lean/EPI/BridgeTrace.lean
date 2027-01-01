import EPI.BridgeInverse

/-! The trace on the old arm is a polynomial in the two pencil coordinates. Evaluation on the normalization is ordinary binary substitution. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}

def trace (s q : Bin K) : Bin K →+* Bin K :=
  (atPair s q).comp (MvPolynomial.map C)

theorem trace_eq (s q P : Bin K) : trace s q P = plug s q P := by
  have l : trace s q = plug s q := by
    ext i
    · simp [trace,plug]
    · fin_cases i <;> simp [trace,plug]
  exact DFunLike.congr_fun l P

theorem value_trace (s q P : Bin K) (u v : K) :
    atPair u v (trace s q P) = atPair (atPair u v s) (atPair u v q) P := by
  rw [trace_eq,pair_plug]

theorem trace_hom (p : P.IsHomogeneous m) (i : s.IsHomogeneous 2) (j : q.IsHomogeneous 2) :
    (trace s q P).IsHomogeneous (2*m) := by
  rw [trace_eq]
  exact plug_hom p i j

theorem trace_formula (s q P : Bin K) :
    atPair 1 0 (change s q (MvPolynomial.map C P)) = trace s q P := by
  rw [pair_change,mul_one,mul_zero,mul_one,zero_add]
  rfl

theorem generated.trace (h : generated s q m F) :
    ∃ P : Bin K, P.IsHomogeneous m ∧ atPair 1 0 F = Bridge.trace s q P := by
  obtain ⟨P,l,rfl⟩ := h
  exact ⟨P,l,trace_formula _ _ _⟩

def conic (K : Type*) [Field K] : Bin K := quadratic 0 1
theorem conic_value (u v : K) : atPair u v (conic K) = u^2 + 2 * v^2 := by
  simp [conic,quadratic,map_ofNat]

theorem axis_value (u v : K) : atPair u v (axis K) = u*v := by simp [axis]

theorem axis_form (K : Type*) [Field K] : (axis K).IsHomogeneous 2 :=
  (isHomogeneous_X K (0:Fin 2)).mul (isHomogeneous_X K 1)

theorem conic_form (K : Type*) [Field K] : (conic K).IsHomogeneous 2 := quadratic_hom _ _

end
end EPI.Incidence.Coble.Bridge
