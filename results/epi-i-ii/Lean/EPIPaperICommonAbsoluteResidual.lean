import EPIPaperICommonAbsoluteTrials

/-! Actual restrictions and the linked maximum for the absolute strip -/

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
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! The two axes, the slow projection and the integral degrees after specialization -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

theorem FixedTrial.lattice (t : FixedTrial a D P z x f) : LatticeData D P z x f :=
  ⟨t.contact,t.exact,t.value⟩

namespace FixedTrial

theorem slow_K (t : FixedTrial a D P z x f) :
    (Kdot (Mixed.residual D P-Cusp.slow):ℝ) = x.k-1 :=
  t.lattice.slow_K

theorem slow_euler (t : FixedTrial a D P z x f) :
    (euler (Mixed.residual D P-Cusp.slow):ℝ)=x.slowEuler f (euler D) :=
  t.lattice.slow_euler

theorem slow_projection (t : FixedTrial a D P z x f) :
    (norm (projection (Mixed.residual D P-Cusp.slow)):ℝ)=x.slowSquare f (euler D) :=
  t.lattice.slow_projection

theorem coordinates (t : FixedTrial a D P z x f) :
    (pair (Mixed.residual D P) ray:ℝ)=3*x.s ∧
    (pair (Mixed.residual D P) secondAxis:ℝ)=3*x.ell :=
  t.lattice.coordinates

theorem degree_eq (t : FixedTrial a D P z x f) :
    ((Mixed.residual D P).1:ℝ)=5*x.ell+x.s+3*x.k :=
  t.lattice.degree_eq

theorem degrees (t : FixedTrial a D P z x f) :
    fast.1 ≤ (Mixed.residual D P).1 ∧ Cusp.slow.1 ≤ (Mixed.residual D P).1 := by
  have b := t.numeric.box
  have p : (67:ℝ) ≤ (Mixed.residual D P).1 := by
    linarith only [t.degree_eq,b.room.1,b.height.1,b.index_bounds.1]
  have h : (67:ℤ) ≤ (Mixed.residual D P).1 := by exact_mod_cast p
  exact ⟨h,le_trans (by decide : Cusp.slow.1 ≤ (67:ℤ)) h⟩

theorem slow_axis (t : FixedTrial a D P z x f) :
    (pair (Mixed.residual D P-Cusp.slow) ray:ℝ)=3*(x.s-3) :=
  t.lattice.slow_axis

theorem shift_degree (t : FixedTrial a D P z x f) :
    0 < (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)).1 := by
  have a : (0:ℝ) < (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)).1 := by
    rw [EPI.Mixed.shift,Prod.fst_sub,projection_degree]
    simp only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,
      show Cusp.slow.1=6 from rfl,show ray.1=15 from rfl]
    push_cast
    have b := t.numeric.box
    linarith only [b.index_bounds.2,b.room.1,b.height.1,t.degree_eq,t.slow_K]
  exact_mod_cast a

end FixedTrial
end

section
/-! Nonnegative orders for the translated slow adjoint on the new boxes -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

namespace FixedTrial

theorem weak (h : Effective.Ten.Fixed D.2 D.1) (i : Ten) :
    0.998*Effective.Ten.mean D.2 ≤ D.2 i := by
  have t := Effective.Ten.spread_one D.2 i
  unfold Effective.Ten.deviation at t
  have p := h.scale
  have r : 0 ≤ Effective.Ten.mean D.2 := by linarith only [p]
  by_contra! z
  have c : 0.002*Effective.Ten.mean D.2 ≤ Effective.Ten.mean D.2-(D.2 i:ℝ) := by
    linarith only [z]
  have u := pow_le_pow_left₀ (mul_nonneg (by norm_num) r) c 2
  linarith only [u,t,h.spread,mul_le_mul_of_nonneg_right p r,p]

theorem budget (b : Rect a x) :
    23*x.a+x.b+23 ≤ 0.998*x.M ∧ 21*x.a+2*x.b+21 ≤ 0.998*x.M := by
  constructor
  · linarith only [b.width.fast.2,b.width.slow.2,b.scale]
  have l : -0.000370*x.M-58 ≤ x.t := by
    have r := b.mark
    cases a <;> simp only [Absolute.Zone.allows] at r <;> linarith only [r.1,b.scale]
  rw [Site.a,Site.b]
  linarith only [b.scale,b.degree.1,l,b.height.1,b.index_bounds.1]

theorem orders (t : FixedTrial a D P z x f)
    (h : Effective.Ten.Fixed D.2 D.1) :
    Nonnegative (Mixed.residual D P-fast) ∧ Nonnegative (Mixed.residual D P-Cusp.slow) := by
  obtain ⟨a,b⟩ := budget t.numeric.box
  rw [t.exact.fast,t.exact.slow,t.physical.1] at a b
  refine ⟨⟨sub_nonneg.mpr t.degrees.1,?_⟩,⟨sub_nonneg.mpr t.degrees.2,?_⟩⟩
  all_goals
    intro i
    have w := weak (D:=D) h i
    have y : 23*P.a+P.b+23 ≤ D.2 i := by exact_mod_cast a.trans w
    have u : 21*P.a+2*P.b+21 ≤ D.2 i := by exact_mod_cast b.trans w
    rw [t.contact.residual_eq]
    by_cases k : i=0 <;> simp [fast,Cusp.slow,systemClass,k] at y u ⊢ <;> omega

end FixedTrial
end

section
/-! The fast class has negative intersection and the middle lift alone uses translation -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

namespace FixedTrial

theorem fast_remove [IsAlgClosed K] (t : FixedTrial a D P z x f) (h : SurfaceTest v) :
    Site.Removes (h0 v (Mixed.residual D P-fast)) (x.ell-4) (3*(x.s-14))
      (2*x.fastSquare f (euler D)) :=
  t.lattice.fast_remove h

theorem slow_remove [IsAlgClosed K] (t : FixedTrial a D P z x f) (h : SurfaceTest v) :
    Site.Removes (h0 v (Mixed.residual D P-Cusp.slow)) x.ell x.height
      (x.slowSquare f (euler D)) :=
  t.lattice.slow_remove h

theorem shift_exact [IsAlgClosed K] (t : FixedTrial a D P z x f)
    (g : Effective.Ten.Fixed D.2 D.1)
    (h : SurfaceTest v) (n : NullOne v) (w : a = .middle)
    (c : x.k^2+2*x.k*x.height < x.slowSquare f (euler D)) :
    (h0 v (Mixed.residual D P-Cusp.slow):ℝ) ≤ x.slowEuler f (euler D) := by
  have m := t.numeric.box.index.1
  rw [w] at m
  norm_num [Absolute.Zone.bottom] at m
  have q : (0:ℝ) ≤ (Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1 := by
    linarith only [m,t.slow_K]
  have u : ((Kdot (Mixed.residual D P-Cusp.slow):ℝ)+1)^2 <
      norm (EPI.Mixed.shift (Mixed.residual D P-Cusp.slow)) := by
    rw [EPI.Mixed.shift_square]
    push_cast
    rw [t.slow_projection,t.slow_K,t.slow_axis,sub_add_cancel]
    exact lt_sub_iff_add_lt.mpr c
  have y := (t.orders g).2
  have w := h.shift_sections n y (by exact_mod_cast q) t.shift_degree (by exact_mod_cast u)
  rw [← h0_eq y.1] at w
  rw [← t.slow_euler]
  exact le_of_eq (by exact_mod_cast w)

end FixedTrial
end

section
/-! The actual bound for the linked maximum in the absolute strip -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

namespace FixedTrial

theorem direct [IsAlgClosed K] (t : FixedTrial a D P z x f)
    (g : Effective.Ten.Fixed D.2 D.1)
    (h : SurfaceTest v) (n : NullOne v) :
    Target v (Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (Mixed.residual D P) Cusp.slow) ≤ max 0 (euler D) := by
  have l := Absolute.direct t.numeric.toLevel t.room t.sides
    (t.fast_remove h) (t.slow_remove h) (t.shift_exact g h n)
  exact t.lattice.link t.degrees l

end FixedTrial
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
