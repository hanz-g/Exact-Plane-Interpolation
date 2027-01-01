import EPI.RotationPoles

/-! The two possible lifts are in bijection with the two tested phases. Parity is the sole discrete input to this choice. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace Problem

variable {r : Problem} {t : ℝ}

theorem Near.small_range (w : r.Near t) : 0.345 ≤ r.small t ∧ r.small t ≤ 0.445 := by
  unfold small
  constructor <;> linarith only [w.ratio.1,w.ratio.2,w.loss.1,w.loss.2,w.drift.1,w.drift.2]

theorem Narrow.phase (u : r.Narrow) (t : ℝ) :
    2*r.small t = r.b-2*(r.e:ℝ)-(9+r.σ t)*r.n := by
  unfold small δ ε
  rw [u.count]
  ring

theorem Narrow.parity (u : r.Narrow) (v : ℤ) :
    ∃ μ : ℤ, (μ=0 ∨ μ=1) ∧ ∃ k : ℤ, (μ+9)*r.n+2*r.e-r.b = 2*k+v := by
  have := u.size
  have := u.even
  unfold n
  by_cases h : (9*((r.a-1:ℕ):ℤ)+2*r.e-r.b-v)%2=0
  · exact ⟨0,Or.inl rfl, (9*((r.a-1:ℕ):ℤ)+2*r.e-r.b-v)/2,by norm_num; omega⟩
  exact ⟨1,Or.inr rfl, (10*((r.a-1:ℕ):ℤ)+2*r.e-r.b-v)/2,by norm_num; omega⟩

theorem Near.realize (w : r.Near t) (v : ℤ) (h : v=0 ∨ v=1) :
    ∃ μ : ℤ, (μ=0 ∨ μ=1) ∧ (w.family μ).β = r.small t+(v:ℝ)/2 := by
  obtain ⟨μ,a,k,b⟩ := w.narrow.parity v
  have p := congrArg (fun x : ℤ => (x:ℝ)) b
  push_cast at p
  have y : (w.family μ).last (w.family μ).n = r.small t+(v:ℝ)/2+k := by
    change (μ:ℝ)*r.n/2-r.σ t*((r.n:ℝ)-r.n/2)=_
    linarith only [w.narrow.phase t,p]
  refine ⟨μ,a,?_⟩
  rw [Family.β,y,Int.fract_add_intCast,Int.fract_eq_self]
  rcases h with rfl|rfl <;> push_cast <;> constructor <;>
    linarith only [w.small_range.1,w.small_range.2]

end Problem

end
end EPI.Moment.Rotation
