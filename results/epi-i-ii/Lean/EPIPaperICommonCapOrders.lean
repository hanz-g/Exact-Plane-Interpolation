import EPIPaperICommonCapProjection
import EPIPaperICommonCapTranslation

/-! The actual residual orders and translated adjoint vanishings -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}


section
/-! Both residual plane systems have nonnegative orders in the full closed caps -/
theorem weak_orders (h : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (i : Ten) : 0.998*Effective.Ten.mean D.2 ≤ D.2 i := by
  have t := Effective.Ten.spread_one D.2 i
  have b : Effective.Ten.mass D.2 ≤ 0.000001807*Effective.Ten.mean D.2^2 :=
    h.spread.le.trans (mul_le_mul_of_nonneg_right j.parameters.2.2.1 (sq_nonneg _))
  unfold Effective.Ten.deviation at t
  by_contra! z
  have c : 0.002*Effective.Ten.mean D.2 ≤ Effective.Ten.mean D.2-(D.2 i:ℝ) := by
    linarith only [z]
  have a := pow_le_pow_left₀ (mul_nonneg (by norm_num) h.posM.le) c 2
  linarith only [a,t,b,sq_pos_of_pos h.posM]

theorem order_budget {x : Site} (b : Box j x) :
    23*x.a+x.b+23 ≤ 0.998*x.M ∧ 21*x.a+2*x.b+21 ≤ 0.998*x.M := by
  have m := b.scale
  have p := b.degree.1
  have a := b.mark.1
  have c := b.mark.2
  have y := b.lattice.1
  have u := b.lattice.2
  have k := b.residue.1
  rw [Site.a,Site.b]
  cases j <;> simp only [Row.mean,Row.α,Row.β,Row.B] at m a c u
  all_goals constructor <;> linarith only [m,p,a,c,y,u,k]

namespace Trial
variable {x : Site} {f : ℝ}

theorem orders (t : Trial j D P z x f)
    (h : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2)) :
    Nonnegative (Mixed.residual D P-fast) ∧ Nonnegative (Mixed.residual D P-Cusp.slow) := by
  obtain ⟨a,b⟩ := order_budget t.numeric.box
  rw [t.exact.fast,t.exact.slow,t.physical.1] at a b
  refine ⟨⟨sub_nonneg.mpr t.degrees.1,?_⟩,⟨sub_nonneg.mpr t.degrees.2,?_⟩⟩
  all_goals
    intro i
    have w := weak_orders (D:=D) h i
    have y : 23*P.a+P.b+23 ≤ D.2 i := by exact_mod_cast a.trans w
    have u : 21*P.a+2*P.b+21 ≤ D.2 i := by exact_mod_cast b.trans w
    rw [t.contact.residual_eq]
    by_cases k : i=0 <;> simp [fast,Cusp.slow,systemClass,k] at y u ⊢ <;> omega
end Trial
end

section
/-! Use the common numerical margin on the actual shifted slow projection -/
section
variable {x : Site} {f : ℝ}

theorem LatticeData.slow_axis (t : LatticeData D P z x f) :
    (pair (Mixed.residual D P-Cusp.slow) ray:ℝ)=3*(x.s-3) := by
  rw [sub_eq_add_neg,pair_add,pair_neg,axis_numbers.2.1]
  push_cast
  linarith only [t.coordinates.1]
end

namespace Trial
variable {x : Site} {f : ℝ}

theorem slow_axis (t : Trial j D P z x f) :
    (pair (Mixed.residual D P-Cusp.slow) ray:ℝ)=3*(x.s-3) :=
  t.lattice.slow_axis

theorem shift_degree (t : Trial j D P z x f) :
    0 < (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)).1 := by
  have a : (0:ℝ) < (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)).1 := by
    rw [EPI.Mixed.shift,Prod.fst_sub,projection_degree]
    simp only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,
      show Cusp.slow.1=6 from rfl,show ray.1=15 from rfl]
    push_cast
    have b := t.numeric.box
    linarith only [b.residue.2,b.large.2.1,b.lattice.1,t.degree_eq,t.slow_K]
  exact_mod_cast a

theorem shift_square (t : Trial j D P z x f)
    (c : x.Clearance f (euler D) (scatter D)) :
    (Kdot (Mixed.residual D P-Cusp.slow)+1)^2 <
      norm (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)) := by
  have h := mul_le_mul_of_nonneg_right t.numeric.box.residue.2 c.height.le
  have u : ((Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1)^2 <
      norm (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)) := by
    rw [EPI.Mixed.shift_square]
    push_cast
    rw [t.slow_projection,t.slow_K,t.slow_axis]
    linarith only [h,c.distance]
  exact_mod_cast u

theorem actual_adjoint [IsAlgClosed K] (t : Trial j D P z x f)
    (a : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (h : SurfaceTest v) (n : NullOne v) (c : x.Clearance f (euler D) (scatter D)) :
    (finrank K (sections v (Mixed.residual D P-Cusp.slow)):ℤ) =
      euler (Mixed.residual D P-Cusp.slow) := by
  have q : (0:ℝ) ≤ (Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1 := by
    linarith only [t.numeric.box.residue.1,t.slow_K]
  exact h.shift_sections n (t.orders a).2 (by exact_mod_cast q) t.shift_degree (t.shift_square c)
end Trial
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
