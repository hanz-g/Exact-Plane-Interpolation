import EPIPaperICommonTwinSizes
import EPIPaperICommonTwinSignedVanishing

/-! An unconditional residual maximum for both lifts on the marked model, using the signed translation. -/

namespace EPI.Mixed.Effective.Twin
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
variable {g : Strip} {x y : Site} {i l : ℤ} {r : Bool} {f χ H W z : ℝ} {P : Powers}


section
/-! Both integral residuals have nonnegative orders on the enlarged rectangle. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.TwoWeights.Applications FastCurve Cusp
open EPI.Incidence.Coble.TwoWeights EPI.Incidence.Coble.SmoothingWithArcs
variable {D : Coble.Div} {z₀ : ℚ} {K : Type*} [Field K] {v : Ten → K × K}

theorem Realized.lattice (a : Realized (numbers D) P x f z₀) :
    LatticeData D P z₀ x f := by
  refine ⟨a.contact,a.exact,?_⟩
  rw [a.contact.residual_euler,a.value,add_sub_cancel_left]

theorem Realized.degrees (t : Realized (numbers D) P x f z₀) :
    fast.1 ≤ (Mixed.residual D P).1 ∧ Cusp.slow.1 ≤ (Mixed.residual D P).1 := by
  have b := t.speed.box
  have p : (67:ℝ) ≤ (Mixed.residual D P).1 := by
    linarith only [t.lattice.degree_eq,b.room.1,b.lattice.1,b.residue.1]
  have h : (67:ℤ) ≤ (Mixed.residual D P).1 := by exact_mod_cast p
  exact ⟨h,le_trans (by decide : Cusp.slow.1 ≤ (67:ℤ)) h⟩

theorem Rectangle.budget (b : Rectangle x) :
    23*x.a+x.b+23 ≤ 0.998*x.M ∧ 21*x.a+2*x.b+21 ≤ 0.998*x.M := by
  rw [Site.a,Site.b]
  constructor <;> linarith only [b.scale,b.degree.1,b.mark.1,b.mark.2,
    b.lattice.1,b.lattice.2,b.residue.1,b.residue.2]

theorem Realized.nonnegative (t : Realized (numbers D) P x f z₀)
    (h : Effective.Cone .large (Ten.mean D.2) (Ten.norm D.2)) :
    Nonnegative (Mixed.residual D P-Cusp.slow) := by
  obtain ⟨a,b⟩ := t.speed.box.budget
  rw [t.exact.fast,t.exact.slow,t.lattice.physical.1] at a b
  refine ⟨sub_nonneg.mpr t.degrees.2,fun i => ?_⟩
  have w := weak_orders (D:=D) h i
  have y : 23*P.a+P.b+23 ≤ D.2 i := by exact_mod_cast a.trans w
  have u : 21*P.a+2*P.b+21 ≤ D.2 i := by exact_mod_cast b.trans w
  rw [t.contact.residual_eq]
  by_cases k : i=0 <;> simp [Cusp.fast,Cusp.slow,systemClass,k] at y u ⊢ <;> omega
end

section
/-! In the negative strip the height is at least thirty-nine and the absolute shift is at most thirty-eight. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.TwoWeights.Applications FastCurve Cusp
open EPI.Incidence.Coble.TwoWeights EPI.Incidence.Coble.SmoothingWithArcs
variable {D : Coble.Div} {z₀ : ℚ} {K : Type*} [Field K] {v : Ten → K × K}

theorem Realized.shift_degree (t : Realized (numbers D) P x f z₀) :
    0 < (translateBy (Mixed.residual D P-Cusp.slow)
      |Kdot (Mixed.residual D P-Cusp.slow)+1|).1 := by
  have a : (0:ℝ) < (translateBy (Mixed.residual D P-Cusp.slow)
      |Kdot (Mixed.residual D P-Cusp.slow)+1|).1 := by
    rw [translateBy,Prod.fst_sub,projection_degree]
    simp only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,
      show Cusp.slow.1=6 from rfl,show ray.1=15 from rfl]
    push_cast
    have b := t.speed.box
    rw [t.lattice.slow_K,sub_add_cancel]
    have l : |x.k| ≤ 75 := abs_le.mpr ⟨by linarith only [b.residue.1],b.residue.2⟩
    linarith only [l,b.room.1,b.lattice.1,b.residue.1,t.lattice.degree_eq]
  exact_mod_cast a

theorem Realized.above (t : Realized (numbers D) P x f z₀)
    (n : Kdot (Mixed.residual D P-Cusp.slow)+1 < 0) :
    |Kdot (Mixed.residual D P-Cusp.slow)+1| < pair (Mixed.residual D P-Cusp.slow) ray := by
  have a : (Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1 < 0 := by exact_mod_cast n
  have b := t.lattice.slow_K
  have c : x.k < 0 := by linarith only [a,b]
  have d : |(Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1| <
      pair (Mixed.residual D P-Cusp.slow) ray := by
    rw [abs_of_neg a,t.lattice.slow_axis]
    linarith only [t.neg c,b,t.speed.box.residue.1]
  exact_mod_cast d

theorem Realized.shift_exact [IsAlgClosed K] (t : Realized (numbers D) P x f z₀)
    (a : Effective.Cone .large (Ten.mean D.2) (Ten.norm D.2))
    (h : SurfaceTest v) (n : NullOne v)
    (c : x.k^2+2*|x.k| * x.height < x.slowSquare f (euler D)) :
    (h0 v (Mixed.residual D P-Cusp.slow):ℝ) ≤ x.slowEuler f (euler D) := by
  have r := t.lattice
  have u : ((Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1)^2+
      2*|(Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1| * pair (Mixed.residual D P-Cusp.slow) ray <
      EPI.Incidence.Coble.norm (projection (Mixed.residual D P-Cusp.slow)) := by
    rw [r.slow_projection,r.slow_K,r.slow_axis,sub_add_cancel]
    exact c
  have y := t.nonnegative a
  have m := h.signed_sections n y t.above t.shift_degree (by exact_mod_cast u)
  rw [← h0_eq y.1] at m
  rw [← r.slow_euler]
  exact le_of_eq (by exact_mod_cast m)
end

section
/-! On the actual marked surface either crossing bounds the entire linked maximum without a residual hypothesis. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Coble.TwoWeights.Applications FastCurve Cusp
open EPI.Incidence.Coble.TwoWeights EPI.Incidence.Coble.SmoothingWithArcs
variable {D : Coble.Div} {z₀ : ℚ} {K : Type*} [Field K] {v : Ten → K × K}

theorem Realized.direct [IsAlgClosed K] (t : Realized (numbers D) P x f z₀)
    (a : Effective.Cone .large (Ten.mean D.2) (Ten.norm D.2))
    (h : SurfaceTest v) (n : NullOne v) :
    Target v (Mixed.residual D P) (fastNeed D P z₀) (slowNeed D P z₀)
      (pair (Mixed.residual D P) Cusp.slow) ≤ max 0 (euler D) := by
  have y := t.lattice
  have s := (scatter_bounds D a).2
  rw [← y.physical.1] at s
  exact y.link t.degrees (both_bounds t.speed.box t.high t.interval.1 t.interval.2 s y.split_square
    (y.fast_remove h) (y.slow_remove h) (t.shift_exact a h n))
end

end
end EPI.Mixed.Effective.Twin
