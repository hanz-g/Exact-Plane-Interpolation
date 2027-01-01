import EPI.BridgeTrace

/-! Faithfulness of restriction to the old arm. A binary form that vanishes after the pencil substitution is divisible by the first coordinate, and induction concludes. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}

theorem x_dvd [Infinite K] (h : P.IsHomogeneous m) (p : atPair 0 1 P = 0) :
    (X (0:Fin 2) : Bin K) ∣ P := by
  apply kernel_coordinate P ![0,X 1] 0 rfl
  · intro j k
    fin_cases j
    · exact (k rfl).elim
    rfl
  change plug 0 (X 1) P = 0
  apply pair_ext
  intro a b
  have l := pair_scale h b 0 1
  rw [pair_plug,map_zero,pair_right]
  simpa [p] using l

theorem trace_injective [Infinite K] (h : P.IsHomogeneous m)
    (j : trace (axis K) (conic K) P = 0) : P = 0 := by
  induction m generalizing P with
  | zero =>
    have t := homogeneousComponent_eq_self h
    rw [homogeneousComponent_zero] at t
    have u := congrArg (atPair 1 0) j
    rw [value_trace,← t,pair_const,map_zero (atPair (1:K) 0)] at u
    rw [← t,u,map_zero C]
  | succ m ih =>
    have u := congrArg (atPair 1 0) j
    rw [value_trace,axis_value,conic_value,map_zero] at u
    obtain ⟨b,l⟩ := x_dvd h (by simpa using u)
    rw [l,map_mul,show trace (axis K) (conic K) (X 0) = axis K by simp [trace]] at j
    rw [l,show m+1=1+m from Nat.add_comm _ _] at h
    rw [l,ih (homogeneous_quotient (isHomogeneous_X K 0) (X_ne_zero _) h)
      ((mul_eq_zero.mp j).resolve_left (axis_nonzero K)),mul_zero]

theorem unique [Infinite K] (h : generated (axis K) (conic K) m F)
    (k : generated (axis K) (conic K) m G) (a : atPair 1 0 F = atPair 1 0 G) : F = G := by
  obtain ⟨P,t,rfl⟩ := h
  obtain ⟨Q,v,rfl⟩ := k
  rw [trace_formula,trace_formula] at a
  have l := trace_injective (t.sub v) (by rw [map_sub,a,sub_self])
  rw [sub_eq_zero.mp l]

end
end EPI.Incidence.Coble.Bridge
