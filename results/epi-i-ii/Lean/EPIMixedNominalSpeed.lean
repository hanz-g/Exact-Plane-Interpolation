import EPIMixedArbitraryEuler

/-! Assign the nominal speed and choose the nearby rational with the required denominator. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def Powers.ratio (P : Powers) := τ P.a P.b

def Data.centreSpeed (y : Data) (P : Powers) :=
  (9+2*((y.e-aim)/((P.a:ℝ)-1))) / P.ratio^2

def Data.nominal (y : Data) (P : Powers) (z : ℝ) :=
  y.e + (9-z*P.ratio^2)*((P.a:ℝ)-1)/2

theorem Data.exists_speed (y : Data) (P : Powers) :
    ∃ z : ℚ, y.centreSpeed P < z ∧ (z:ℝ) < y.centreSpeed P + 1/((P.a:ℝ)^2+1) ∧
      P.b.toNat < z.den :=
  large_denominator (lt_add_of_pos_right _ (by positivity)) _

def Data.velocity (y : Data) (P : Powers) : ℚ := Classical.choose (y.exists_speed P)

theorem Data.velocity_spec (y : Data) (P : Powers) :
    y.centreSpeed P < y.velocity P ∧
    (y.velocity P:ℝ) < y.centreSpeed P + 1/((P.a:ℝ)^2+1) ∧
    P.b.toNat < (y.velocity P).den :=
  Classical.choose_spec (y.exists_speed P)

theorem Data.displacement (y : Data) (P : Powers) (a : 1 < (P.a:ℝ)) (b : 0 < P.ratio)
    (z : ℝ) : y.nominal P z = aim -
      ((z-y.centreSpeed P) * ((P.a:ℝ)-1)) * P.ratio^2/2 := by
  have p := sub_pos.mpr a
  unfold nominal centreSpeed
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {y : ι → Data} {m : ι → ℝ}

variable {P : ι → Powers}

theorem Tends.relative (h : Tends l y m) (p : Near l P m) :
    Tendsto (fun i => ((y i).e-aim) / (((P i).a:ℝ)-1)) l (𝓝 G) := by
  have a := h.e.sub (h.inv.const_mul aim)
  have b := p.a.sub h.inv
  rw [mul_zero,sub_zero] at a
  rw [sub_zero] at b
  have u := a.div b alpha_pos.ne'
  rw [show E₀/α = G from (div_eq_iff alpha_pos.ne').mpr G_eq.symm] at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  simpa only [Pi.div_apply,div_eq_mul_inv,sub_mul,one_mul] using
    (div_div_div_cancel_right₀ hi.ne' ((y i).e-aim) (((P i).a:ℝ)-1))

theorem Tends.speed_centre (h : Tends l y m) (p : Near l P m) :
    Tendsto (fun i => (y i).centreSpeed (P i)) l (𝓝 Z) := by
  have z := (((h.relative p).const_mul 2).const_add 9).div (p.ratio.pow 2)
    (pow_ne_zero _ ratio_pos.ne')
  rwa [show (9+2*G)/U^2 = Z from (div_eq_iff (pow_ne_zero _ ratio_pos.ne')).mpr Z_eq.symm] at z

end
end EPI.Mixed
