import EPI.UpperMatch

/-! The normalized polynomial determines the entire restriction to its
own fiber, since its change of variable is a fractional linear automorphism. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {H P U L : ℕ}
variable {A B D : Contact → K}

theorem inverse_point [CharZero K] {a d x : K} (ha : a ≠ 0) (hd : d ≠ 0) (h : x ≠ -a) :
    ∃ t, 1+d*t ≠ 0 ∧ a*(1-d*t)/(1+d*t) = x := by
  have ax : a+x ≠ 0 := by rw [add_comm];exact mt add_eq_zero_iff_eq_neg.mp h
  let t := (a-x)/((a+x)*d)
  have e : 1+d*t = 2*a/(a+x) := by unfold t;field_simp;ring
  have g : 1-d*t = 2*x/(a+x) := by unfold t;field_simp;ring
  refine ⟨t,by rw [e];exact div_ne_zero (mul_ne_zero (by norm_num) ha) ax,?_⟩
  rw [e,g]
  field_simp

theorem vanish_fiber [CharZero K] (e : Contact) (v : Col H P → K)
    (a : A e ≠ 0) (b : B e ≠ 0) (d : D e ≠ 0)
    (h : J A B D v e = 0) : (encode v).eval (C (A e^2)) = 0 := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (-A e)).infinite_compl.mono ?_)
  intro x hx
  change eval x _ = _
  obtain ⟨t,g,u⟩ := inverse_point a d (show x ≠ -A e from hx)
  have z := J_eval A B D v e t g
  rw [h,eval_zero,u] at z
  have s := (mul_eq_zero.mp z.symm).resolve_left (mul_ne_zero (pow_ne_zero _ g) b)
  rw [eval_zero,← coe_evalRingHom,← eval₂_at_apply,coe_evalRingHom,eval_C]
  exact s

theorem from_J [CharZero K] (reg : Regular A) (hb : ∀ e, B e ≠ 0)
    (hd : ∀ e, D e ≠ 0) (v : Col H P → K) (z : ∀ e, J A B D v e = 0) :
    zMap K (delta A) ∣ encode v := by
  rw [delta_fibers]
  refine Finset.prod_dvd_of_coprime ?_ (fun e _ => (fiber_dvd _ _).mpr
    (vanish_fiber e v (reg.nonzero e) (hb e) (hd e) (z e)))
  intro i _ j _ hij
  apply isCoprime_X_sub_C_of_isUnit_sub
  rw [← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (reg.separated.ne hij))).map C

end
end EPI.Roster.Upper
