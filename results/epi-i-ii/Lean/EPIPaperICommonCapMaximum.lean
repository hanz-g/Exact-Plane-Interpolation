import EPIPaperICommonCapOrders
import EPIPaperICommonCapRestrictions

/-! Two restrictions and the actual linked maximum on the marked plane -/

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
/-! Repeated null restrictions for the original two residual systems -/
theorem axes_null : Null secondAxis ∧ pair ray secondAxis = 9 :=
  ⟨⟨by decide,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

section
variable {x : Site} {f : ℝ}

theorem LatticeData.fast_remove [IsAlgClosed K] (t : LatticeData D P z x f) (h : SurfaceTest v) :
    Site.Removes (h0 v (Mixed.residual D P-fast)) (x.ell-4) (3*(x.s-14))
      (2*x.fastSquare f (euler D)) := by
  have y := h.removes Cusp.primitive axes_null.1 axes_null.2 (Mixed.residual D P-fast)
  have a : (pair (Mixed.residual D P-fast) secondAxis:ℝ)/3=x.ell-4 := by
    rw [sub_eq_add_neg,pair_add,pair_neg,axis_numbers.2.2.1]
    push_cast
    linarith only [t.coordinates.2]
  have b : (pair (Mixed.residual D P-fast) ray:ℝ)=3*(x.s-14) := by
    rw [sub_eq_add_neg,pair_add,pair_neg,axis_numbers.1]
    push_cast
    linarith only [t.coordinates.1]
  rwa [← a,← b,← t.fast_projection,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem LatticeData.slow_remove [IsAlgClosed K] (t : LatticeData D P z x f) (h : SurfaceTest v) :
    Site.Removes (h0 v (Mixed.residual D P-Cusp.slow)) x.ell x.height
      (x.slowSquare f (euler D)) := by
  have y := h.removes Cusp.primitive axes_null.1 axes_null.2 (Mixed.residual D P-Cusp.slow)
  have a : (pair (Mixed.residual D P-Cusp.slow) secondAxis:ℝ)/3=x.ell := by
    rw [sub_eq_add_neg,pair_add,pair_neg,axis_numbers.2.2.2]
    push_cast
    linarith only [t.coordinates.2]
  rwa [a,t.slow_axis,t.slow_projection] at y

theorem LatticeData.link [IsAlgClosed K] (t : LatticeData D P z x f)
    (b : fast.1 ≤ (Mixed.residual D P).1 ∧ Cusp.slow.1 ≤ (Mixed.residual D P).1)
    (l : max (h0 v (Mixed.residual D P-fast):ℝ)
      ((h0 v (Mixed.residual D P-Cusp.slow):ℝ)+x.ts-f*x.ell) ≤ max 0 (euler D:ℝ)) :
    Target v (Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (Mixed.residual D P) Cusp.slow) ≤ max 0 (euler D) := by
  have d := t.contact.deficits D
  rw [(cap_losses _ _ _).1,(cap_losses _ _ _).2] at d
  have r := congrArg (fun i : ℤ => (i:ℝ)) d
  rw [Int.cast_sub,t.value,Int.cast_add] at r
  obtain ⟨u,w⟩ := b
  rw [← (cap_pairs t.contact t.exact).2.1,r,
    h0_eq (sub_nonneg.mpr u),h0_eq (sub_nonneg.mpr w)] at l
  unfold Target
  exact_mod_cast l
end

namespace Trial
variable {x : Site} {f : ℝ}

theorem fast_remove [IsAlgClosed K] (t : Trial j D P z x f) (h : SurfaceTest v) :
    Site.Removes (h0 v (Mixed.residual D P-fast)) (x.ell-4) (3*(x.s-14))
      (2*x.fastSquare f (euler D)) :=
  t.lattice.fast_remove h

theorem slow_remove [IsAlgClosed K] (t : Trial j D P z x f) (h : SurfaceTest v) :
    Site.Removes (h0 v (Mixed.residual D P-Cusp.slow)) x.ell x.height
      (x.slowSquare f (euler D)) :=
  t.lattice.slow_remove h

end Trial
end

section
/-! Control the linked maximum, with no moving-part estimate or residual rank premise -/
namespace Trial
variable {x : Site} {f : ℝ}

theorem shift_exact [IsAlgClosed K] (t : Trial j D P z x f)
    (a : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (h : SurfaceTest v) (n : NullOne v)
    (c : x.k^2+2*x.k*x.height < x.slowSquare f (euler D)) :
    (h0 v (Mixed.residual D P-Cusp.slow):ℝ) ≤ x.slowEuler f (euler D) := by
  have q : (0:ℝ) ≤ (Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1 := by
    linarith only [t.numeric.box.residue.1,t.slow_K]
  have u : ((Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1)^2 <
      norm (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)) := by
    rw [EPI.Mixed.shift_square]
    push_cast
    rw [t.slow_projection,t.slow_K,t.slow_axis,sub_add_cancel]
    exact lt_sub_iff_add_lt.mpr c
  have y := (t.orders a).2
  have w := h.shift_sections n y (by exact_mod_cast q) t.shift_degree (by exact_mod_cast u)
  rw [← h0_eq y.1] at w
  rw [← t.slow_euler]
  exact le_of_eq (by exact_mod_cast w)

theorem direct [IsAlgClosed K] (t : Trial j D P z x f)
    (e : Extra j x f) (a : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    (h : SurfaceTest v) (n : NullOne v) :
    Target v (Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (Mixed.residual D P) Cusp.slow) ≤ max 0 (euler D) := by
  have z' := (scatter_bounds D a).2
  rw [← t.physical.1] at z'
  have l := Site.direct t.numeric.box t.crossed e z' t.split_square
    (t.fast_remove h) (t.slow_remove h) (t.shift_exact a h n)
  exact t.lattice.link t.degrees l
end Trial
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
