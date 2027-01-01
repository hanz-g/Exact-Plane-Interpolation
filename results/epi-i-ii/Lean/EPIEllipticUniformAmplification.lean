import EPIEllipticPeriodDirection

/-! A single absolute value works uniformly for all labelings and every degree up to 0.095 of the scale. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

theorem beats_affine {x a t C : ℝ} (hx : 0 < x) (ha : 0 < a) (ht : 0 < t)
    (hy : a*t ≤ Real.log x) (b : 4*C/a^2 < t) : 1 + t*C < x := by
  have p : a*t/2 + 1 ≤ Real.sqrt x := by
    have e := Real.add_one_le_exp (Real.log x / 2)
    rw [Real.exp_half,Real.exp_log hx] at e
    exact le_trans (by linarith only [hy]) e
  have z := pow_le_pow_left₀ (by positivity) p 2
  rw [Real.sq_sqrt hx.le] at z
  have y := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < a^2)).mp b) ht
  nlinarith only [y,z,mul_pos ha ht]

theorem shift_log (D : Coble.Div) (n : ℤ) (σ : Fin 9 → Fin 9) (v : AbsoluteValue Fld ℝ) :
    Real.log (v (scalar D n σ)) = Real.log (v (scalar D 0 σ)) - 2*n*Real.log (v w) := by
  rw [log_scalar D n 0,log_scalar D 0 0,Int.cast_zero]
  ring

variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ}
    {u : ℝ} {n : ι → ℤ}

theorem uniform_log (h : Along l q m r (fun _ => 1)) {v : AbsoluteValue Fld ℝ}
    (hv : 1 < v w) :
    ∀ᶠ i in l, ∀ (σ : Fin 9 → Fin 9) (n : ℤ), n ≤ 0.095*m i →
      0.07*Real.log (v w)*m i < Real.log (v (scalar (q i) n σ)) := by
  apply eventually_all.mpr
  intro σ
  have p := Real.log_pos hv
  have t := log_limit h (n:=fun _ => 0) (u:=0) (by simp; exact tendsto_const_nhds) σ v
  have c : 0.26*Real.log (v w) < (73-23*r-2*0)*Real.log (v w) :=
    mul_lt_mul_of_pos_right (by linarith [root_bounds.2]) p
  filter_upwards [h.data.pos,t.eventually (lt_mem_nhds c)] with i a f
  intro n b
  have e := (lt_div_iff₀ a).mp f
  rw [shift_log]
  linarith only [e,mul_le_mul_of_nonneg_right b p.le]

theorem uniform_growth (h : Along l q m r (fun _ => 1)) {v : AbsoluteValue Fld ℝ}
    (hv : 1 < v w) (ξ : Fld) :
    ∀ᶠ i in l, ∀ (σ : Fin 9 → Fin 9) (n : ℤ), n ≤ 0.095*m i →
      1 + n*v ξ < v (scalar (q i) n σ) := by
  have p := Real.log_pos hv
  filter_upwards [h.data.pos,uniform_log h hv,
    h.grows.eventually_gt_atTop (4*(0.095*v ξ)/(0.07*Real.log (v w))^2)] with i a f g
  intro σ n b
  have u := beats_affine (v.pos_iff.mpr (scalar_ne _ _ _)) (by positivity) a (f σ n b).le g
  linarith only [u,mul_le_mul_of_nonneg_right b (v.nonneg ξ)]

end
end EPI.Elliptic
