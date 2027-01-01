import EPI.NumeratorDivision

/-! Leading terms on each weighted arc of (13.4), before division.
The free polynomial variable records all paired coefficients at once. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d : ℕ} {K : Type*} [Field K]

theorem inner_init (b : K) (p : K[X]) :
    Initial 0 (C (p.eval b)) (arc b (C p)) := by
  rw [arc_C]
  apply Initial.at_zero
  rw [← coeff_zero_eq_eval_zero,zMap,coe_mapRingHom,coeff_map,taylor_coeff_zero]

theorem product_init (a : Contact → K) (e : Contact) :
    Initial 1 (C (tangent a e)) (arc (a e) (C (product a))) := by
  rw [arc_C,zMap,coe_mapRingHom]
  constructor
  · rw [pow_one,X_dvd_iff,coeff_map,taylor_coeff_zero,at_branch,map_zero]
  rw [coeff_map,taylor_coeff_one,tangent]

theorem L_init (b : K) : Initial 2 X (arc b (L K)) := by
  rw [L,arc_bump]
  exact bump_initial

variable [CharZero K] [IsAlgClosed K]

theorem E_init (c : K) (e : Contact) :
    Initial 2 (C (tangent (param c) e)^2) (arc (param c e) (E c)) := by
  have g := product_init (param c) e
  have b := (inner_init (param c e) (B c)).mul (L_init (param c e))
  have s := g.add (b.drop (show 1 < 0+2 by decide))
  rw [E,map_mul,map_add,map_mul,sq]
  rw [add_zero] at s
  exact g.mul s

def face (c : K) (e : Contact) (a : BasisIndex d) :=
  C ((tr c a).eval (param c e)) * X^(d/6-power a) *
    (C (tangent (param c) e)^2)^power a

theorem form_init (c : K) (e : Contact) (a : BasisIndex d) :
    Initial (2*(d/6)) (face c e a) (arc (param c e) (form c a)) := by
  have n := power_le a
  rw [form,map_mul,map_mul,map_pow,map_pow,
    show 2*(d/6) = 0 + 2*(d/6-power a) + 2*power a by omega]
  exact ((inner_init _ _).mul ((L_init _).pow _)).mul ((E_init c e).pow _)

def boundarySum (c : K) (e : Contact) (v : BasisIndex d → K) :=
  ∑ a, C (v a) * face c e a

theorem numerator_init (c : K) (e : Contact) (v : BasisIndex d → K) :
    Initial (2*(d/6)) (boundarySum c e v) (arc (param c e) (numerator c d v)) := by
  rw [num_eq,map_sum,boundarySum]
  apply Initial.sum
  intro a _
  rw [map_mul]
  have g := (inner_init (param c e) (C (v a))).mul (form_init c e a)
  rw [eval_C,zero_add] at g
  exact g

end
end EPI.Roster.Direct
