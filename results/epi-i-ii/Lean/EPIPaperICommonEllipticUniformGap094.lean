import EPIEllipticSlowInterval

/-! I, 5.1. Control both determinants for any fixed subcritical coefficient. -/

namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r root_bounds)
open scoped Classical
variable {ι : Type*} {l : Filter ι} {q : ι → Coble.Div} {m : ι → ℝ} {B : ℝ}

section
/-! A parameter-dependent positive logarithmic gap for Proposition 5.1. -/
/-- A fixed strict gap suffices. The parameter B is the coefficient called β
in Proposition 5.1, independent of the coefficient β used in the uniform tail. -/
theorem uniform_log_gap (h : Along l q m r (fun _ => 1)) {v : AbsoluteValue Fld ℝ}
    (hv : 1 < v w) (hb : B < (73-23*r)/2) :
    ∃ c > (0:ℝ), ∀ᶠ i in l, ∀ (σ : Fin 9 → Fin 9) (n : ℤ), n ≤ B*m i →
      c*m i < Real.log (v (scalar (q i) n σ)) := by
  let γ := (73-23*r)/2 - B
  have e : 0 < γ := sub_pos.mpr hb
  have p := Real.log_pos hv
  refine ⟨γ*Real.log (v w),mul_pos e p,eventually_all.mpr ?_⟩
  intro σ
  have t := log_limit h (n:=fun _ => 0) (u:=0) (by simp; exact tendsto_const_nhds) σ v
  have d : (2*B+γ)*Real.log (v w) < (73-23*r-2*0)*Real.log (v w) :=
    mul_lt_mul_of_pos_right (by unfold γ; linarith only [hb]) p
  filter_upwards [h.data.pos,t.eventually (lt_mem_nhds d)] with i a f
  intro n b
  have x := (lt_div_iff₀ a).mp f
  rw [shift_log]
  linarith only [x,mul_le_mul_of_nonneg_right b p.le]

theorem uniform_growth_gap (h : Along l q m r (fun _ => 1)) {v : AbsoluteValue Fld ℝ}
    (hv : 1 < v w) (hb : B < (73-23*r)/2) (ξ : Fld) :
    ∀ᶠ i in l, ∀ (σ : Fin 9 → Fin 9) (n : ℤ), n ≤ B*m i →
      1 + n*v ξ < v (scalar (q i) n σ) := by
  obtain ⟨c,e,t⟩ := uniform_log_gap h hv hb
  filter_upwards [h.data.pos,t,h.grows.eventually_gt_atTop (4*(B*v ξ)/c^2)] with i a f g
  intro σ n b
  have u := beats_affine (v.pos_iff.mpr (scalar_ne _ _ _)) e a (f σ n b).le g
  linarith only [u,mul_le_mul_of_nonneg_right b (v.nonneg ξ)]
end

section
/-! Uniform control of both limiting determinants at the requested scale. -/
/-- The determinant estimate holds for both degrees, with no restriction on the
sign chosen for any of the three square roots. -/
theorem model_determinants_gap (h : Along l q m r (fun _ => 1))
    (hb : B < (73-23*r)/2) :
    ∀ᶠ i in l, ∀ (a : ℤ) (n : ℕ) (z : ℝ), (n:ℝ)+1 ≤ B*m i →
      Tests a (numbers (q i)).x n z → Both (q i) a n z := by
  obtain ⟨v,hv⟩ := model_expands
  filter_upwards [uniform_growth_gap h hv hb traceParam] with i g
  intro a n z b t σ A C X hA hC hX
  apply determinant_pair t v
  · rw [norm_eq v hX,norm_eq v hA]
    simpa only [Int.cast_natCast] using g σ n (by push_cast; linarith)
  · rw [norm_eq v hX,norm_eq v hC]
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
      g σ (n+1) (by push_cast; exact b)

/-- The scale parameter of the earlier rank interface occurs only in its upper
bound for b. This implication can therefore be used without changing D or m. -/
theorem interval_below_gap (h : Along l q m r (fun _ => 1))
    (hb : B < (73-23*r)/2) :
    ∀ᶠ i in l, ∀ t : ℝ, 0.095*t ≤ B*m i → FullInterval (q i) t := by
  have w := scale_grows h.data.x (by unfold X₀; linarith [root_bounds.2]) h.grows
  filter_upwards [model_determinants_gap h hb,w.eventually (eventually_ge_atTop 0)] with i g p
  intro t ht
  refine ⟨?_,fun a n z u => g a n z ?_ u.profile⟩
  · exact_mod_cast p
  · simpa only [Nat.cast_add_one] using u.cap.trans ht
end

end
end EPI.Elliptic
