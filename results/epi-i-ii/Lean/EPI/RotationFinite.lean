import EPI.RotationUniform
import EPI.MiddleWitness

/-! Identify the finite and uniform formulas for the actual homogeneous character, the jet lengths and the signed index. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Tail.Middle EPI.Tail.Middle.One

namespace Finite

variable {r : Row} {P : Fin 3 → ℕ → ℤ}

def data (r : Row) := homogeneous r.d r.m r.a r.b (speed r.p r.q)

theorem lam (r : Row) :
    (data r).lam = (τ r.a r.b + σ r.a r.b (speed r.p r.q)-1)/2 ∧
    (data r).σ (data r).base = σ r.a r.b (speed r.p r.q) := by
  simp [Problem.lam,Problem.σ,Problem.base,data,homogeneous,τ,σ,mass]

theorem center (r : Row) (i : ℕ) : (data r).c i = (r.j i:ℝ)/2 := by
  change (i:ℝ)-(r.n:ℝ)/2 = (r.j i:ℝ)/2
  rw [Row.j]
  push_cast
  ring

theorem phase_eq (r : Row) : (data r).κ = phase r := by
  have e : ((r.m:ℤ)%2:ℤ) = ((r.m%2:ℕ):ℤ) := by omega
  change (r.n:ℝ)/4+(((r.m:ℤ)%2:ℤ):ℝ)/2 = _
  rw [e,Int.cast_natCast]
  rfl

theorem characters {l s : ℝ} (h : Characters r P l s) :
    (data r).Characters (liftAt r.m) P (right r) l s := by
  obtain ⟨p,q,x,y,t⟩ := h
  refine ⟨p,q,x,y,fun i a => ?_⟩
  rw [phase_eq,center,Int.cast_natCast]
  simp only [← mul_div_assoc]
  exact t i a

theorem poles (h : RationalPoles r P) :
    (data r).Rational (liftAt r.m) P (right r) := by
  intro ε a
  obtain ⟨l,s,p,b,c,y,z,w⟩ := h ε a
  refine ⟨l,s,?_,?_,?_,characters w⟩
  · rw [(lam r).1,y]
    linarith only [b]
  · rw [(lam r).1,y]
    linarith only [c]
  rw [(lam r).2,z,add_sub_cancel_left,abs_of_pos b]
  exact c

theorem lengths_eq (r : Row) : lengths r.b (speed r.p r.q) = r.lengths := by
  funext i
  rw [lengths,cast_speed,one_div_div,div_mul_eq_mul_div,
    show (r.q:ℝ)*(i+1) = ((r.q*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Row.lengths,Row.quota]
  omega

def model (h : Witness r P) : Model r.d r.m where
  a := r.a
  b := r.b
  z := speed r.p r.q
  parameters := h.parameters
  μ := liftAt r.m
  P := P
  R := right r
  parity := by have := lift_range r.m; omega
  poles := poles h.slopes
  ordered := by
    rw [lengths_eq,h.poles.1]
    exact One.joint h.ready
  value := by
    rw [lengths_eq,h.poles.1]
    exact One.index h.ready h.tests

theorem accepted {d m : ℕ} (x : AcceptedAt d m) : Solo d m := by
  obtain ⟨r,P,rfl,rfl,h⟩ := x
  exact ⟨model h,h.span⟩

end Finite

end
end EPI.Moment.Rotation
