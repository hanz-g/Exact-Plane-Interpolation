import EPIPaperICommonCapCertificate
import EPIPaperICommonEffectiveMoving

/-! Scale, projections, and exact identities for the two residuals -/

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
/-! Euler parity and the projected square of an arbitrary integral marked divisor -/
theorem cap_K (D : Div) : Kdot D = Effective.Ten.total D.2 - 3*D.1 := by
  simp [Kdot,pair,canonical,Effective.Ten.total]
  ring

theorem twice_euler (D : Div) : 2*euler D = 2+norm D-Kdot D := by
  have h (z : ℤ) : 2 ∣ z*(z+1) := by
    rcases (show 2 ∣ z ∨ 2 ∣ z+1 by omega) with u|u
    · exact dvd_mul_of_dvd_left u _
    exact dvd_mul_of_dvd_right u _
  have d : 2 ∣ norm D-Kdot D := by
    have e : norm D-Kdot D=D.1*(D.1+1)+2*D.1-∑ i, D.2 i*(D.2 i+1) := by
      simp only [cap_K,norm,pair,Effective.Ten.total,mul_add,mul_one,sum_add_distrib]
      ring
    rw [e]
    exact dvd_sub (dvd_add (h _) (dvd_mul_right _ _)) (dvd_sum fun i _ => h (D.2 i))
  unfold euler
  omega

theorem cap_euler (D : Div) :
    2*(euler D:ℝ) = 2+(D.1:ℝ)^2-Effective.Ten.norm D.2^2+3*D.1-
      10*Effective.Ten.mean D.2 := by
  have a := congrArg (fun z : ℤ => (z:ℝ)) (twice_euler D)
  rw [cap_K,norm,pair] at a
  push_cast at a
  rw [Effective.Ten.norm_sq,Effective.Ten.mean]
  simp only [sq]
  linarith only [a]

theorem cap_project (D : Div) :
    (norm (projection D):ℝ) = 2*(euler D:ℝ)-2+(Kdot D:ℝ)*((Kdot D:ℝ)+1) := by
  rw [projected_square]
  push_cast
  have t := congrArg (fun z : ℤ => (z:ℝ)) (twice_euler D)
  push_cast at t
  linarith only [t]
end

section
/-! The three intersection coordinates recover the original marked input uniquely -/
def scatter (D : Div) : ℝ := Effective.Ten.mass D.2 - 10/9*Effective.Ten.deviation D.2 0^2

theorem scatter_bounds (D : Div) (a : Effective.Cone j (Effective.Ten.mean D.2)
    (Effective.Ten.norm D.2)) :
    0 ≤ scatter D ∧ scatter D ≤ j.v*(Effective.Ten.mean D.2)^2 := by
  unfold scatter
  refine ⟨sub_nonneg.mpr (Effective.Ten.spread_one _ _),?_⟩
  have u : Effective.Ten.mass D.2 < j.v*(Effective.Ten.mean D.2)^2 := a.spread
  linarith only [u,sq_nonneg (Effective.Ten.deviation D.2 0)]

/-- Every residual computation uses the contact, the two exact powers and the Euler difference. -/
structure LatticeData (D : Div) (P : Powers) (z : ℚ) (x : Site) (f : ℝ) : Prop where
  contact : Contact P z
  exact : Exact x (EPI.Mixed.numbers D) P
  value : (euler (Mixed.residual D P):ℝ)-euler D=f*x.ell

theorem Trial.lattice {x : Site} {f : ℝ} (t : Trial j D P z x f) : LatticeData D P z x f :=
  ⟨t.contact,t.exact,t.value⟩

section
variable {x : Site} {f : ℝ}

theorem LatticeData.physical (t : LatticeData D P z x f) :
    x.M=Effective.Ten.mean D.2 ∧ x.d=D.1 ∧ x.t=Effective.Ten.deviation D.2 0 := by
  have a := (represents D).kd.trans t.exact.kd.symm
  have b := (represents D).marked.trans t.exact.marked.symm
  have c := (represents D).rest.trans t.exact.rest.symm
  simp only [Site.N,Site.e,Site.old,capStrip,Effective.Ten.strip] at a b c
  exact ⟨by linarith only [a,b,c],by linarith only [a,b,c],by linarith only [a,b,c]⟩

theorem LatticeData.cost (t : LatticeData D P z x f) :
    f*x.ell=x.s*x.ell-(x.d^2-10*x.M^2+3*x.d-10*x.M-10/9*x.t^2)/2-Effective.J x.k := by
  have e := t.exact
  rw [← t.value,t.contact.residual_euler]
  rw [Data.deficit,Data.change,← e.fast,← e.slow,← e.marked,← e.rest]
  simp only [Site.a,Site.b,Site.e,Site.old,Site.ell,Effective.J]
  ring

theorem LatticeData.split_square (t : LatticeData D P z x f) :
    2*x.ell*(x.s-3)=x.slowSquare f (euler D)+scatter D := by
  obtain ⟨a,b,c⟩ := t.physical
  have u := t.cost
  rw [b,a,c,Effective.J] at u
  rw [Site.slowSquare,Site.slowEuler,Site.ts,scatter,Effective.Ten.mass]
  linarith only [cap_euler D,u]

theorem LatticeData.fast_K (t : LatticeData D P z x f) :
    (Kdot (Mixed.residual D P-fast):ℝ) = x.k-11 := by
  have c := (cap_pairs t.contact t.exact).2.2
  have k : Kdot fast = 11 := congrArg (fun p => p.2.2) FastCurve.numbers.2.1
  have v : Kdot (Mixed.residual D P-fast) = Kdot (Mixed.residual D P)-Kdot fast := by
    rw [Kdot,Kdot,Kdot,sub_eq_add_neg,pair_add,pair_neg]
    rfl
  rw [v,Int.cast_sub,k,c]; norm_num

theorem LatticeData.slow_K (t : LatticeData D P z x f) :
    (Kdot (Mixed.residual D P-Cusp.slow):ℝ) = x.k-1 := by
  have c := (cap_pairs t.contact t.exact).2.2
  have k : Kdot Cusp.slow = 1 := congrArg (fun p => p.2.2) FastCurve.numbers.2.2
  have v : Kdot (Mixed.residual D P-Cusp.slow) = Kdot (Mixed.residual D P)-Kdot Cusp.slow := by
    rw [Kdot,Kdot,Kdot,sub_eq_add_neg,pair_add,pair_neg]
    rfl
  rw [v,Int.cast_sub,k,c,Int.cast_one]

theorem LatticeData.fast_projection (t : LatticeData D P z x f) :
    (norm (projection (Mixed.residual D P-fast)):ℝ)/2 = x.fastSquare f (euler D) := by
  have a := (cap_pairs t.contact t.exact).1
  rw [cap_project,euler_fast,t.fast_K,Site.fastSquare]
  push_cast
  linarith only [a,t.value]

theorem LatticeData.slow_euler (t : LatticeData D P z x f) :
    (euler (Mixed.residual D P-Cusp.slow):ℝ)=x.slowEuler f (euler D) := by
  rw [euler_slow,Int.cast_sub,Site.slowEuler,(cap_pairs t.contact t.exact).2.1]
  linarith only [t.value]

theorem LatticeData.slow_projection (t : LatticeData D P z x f) :
    (norm (projection (Mixed.residual D P-Cusp.slow)):ℝ)=x.slowSquare f (euler D) := by
  rw [cap_project,t.slow_K,t.slow_euler,Site.slowSquare]
  ring
end

namespace Trial
variable {x : Site} {f : ℝ}

theorem physical (t : Trial j D P z x f) :
    x.M=Effective.Ten.mean D.2 ∧ x.d=D.1 ∧ x.t=Effective.Ten.deviation D.2 0 :=
  t.lattice.physical

theorem cost (t : Trial j D P z x f) :
    f*x.ell=x.s*x.ell-(x.d^2-10*x.M^2+3*x.d-10*x.M-10/9*x.t^2)/2-Effective.J x.k :=
  t.lattice.cost

theorem split_square (t : Trial j D P z x f) :
    2*x.ell*(x.s-3)=x.slowSquare f (euler D)+scatter D :=
  t.lattice.split_square
end Trial
end

section
/-! Match the real estimates to both integral residual classes and projections -/
namespace Trial
variable {x : Site} {f : ℝ}

theorem fast_K (t : Trial j D P z x f) :
    (Kdot (Mixed.residual D P-fast):ℝ) = x.k-11 :=
  t.lattice.fast_K

theorem slow_K (t : Trial j D P z x f) :
    (Kdot (Mixed.residual D P-Cusp.slow):ℝ) = x.k-1 :=
  t.lattice.slow_K

theorem fast_projection (t : Trial j D P z x f) :
    (norm (projection (Mixed.residual D P-fast)):ℝ)/2 = x.fastSquare f (euler D) :=
  t.lattice.fast_projection

theorem slow_euler (t : Trial j D P z x f) :
    (euler (Mixed.residual D P-Cusp.slow):ℝ)=x.slowEuler f (euler D) :=
  t.lattice.slow_euler

theorem slow_projection (t : Trial j D P z x f) :
    (norm (projection (Mixed.residual D P-Cusp.slow)):ℝ)=x.slowSquare f (euler D) :=
  t.lattice.slow_projection
end Trial
end

section
/-! Read the actual two null axes and the residual degree -/
def secondAxis := systemClass 3 0 1

theorem axes (D : Div) :
    (pair D ray:ℝ)=15*D.1-45*Effective.Ten.mean D.2-5*Effective.Ten.deviation D.2 0 ∧
    (pair D secondAxis:ℝ)=3*D.1-9*Effective.Ten.mean D.2+Effective.Ten.deviation D.2 0 := by
  rw [ray,secondAxis,system_pair,system_pair]
  unfold Effective.Ten.deviation Effective.Ten.mean
  push_cast
  exact ⟨by ring,by ring⟩

theorem axis_numbers : pair fast ray = 42 ∧ pair Cusp.slow ray = 9 ∧
    pair fast secondAxis = 12 ∧ pair Cusp.slow secondAxis = 0 := by
  decide +kernel

section
variable {x : Site} {f : ℝ}

theorem LatticeData.coordinates (t : LatticeData D P z x f) :
    (pair (Mixed.residual D P) ray:ℝ)=3*x.s ∧
    (pair (Mixed.residual D P) secondAxis:ℝ)=3*x.ell := by
  obtain ⟨a,b,c⟩ := t.physical
  have u := t.exact.fast
  have w := t.exact.slow
  rw [t.contact.residual_eq]
  obtain ⟨k,l,g,r⟩ := axis_numbers
  simp only [sub_eq_add_neg,pair_add,pair_neg,pair_scale,k,l,g,r]
  push_cast
  rw [(axes D).1,(axes D).2,← u,← w,← a,← b,← c]
  simp only [Site.ell,Site.a,Site.b]
  exact ⟨by ring,by ring⟩

theorem LatticeData.degree_eq (t : LatticeData D P z x f) :
    ((Mixed.residual D P).1:ℝ)=5*x.ell+x.s+3*x.k := by
  have h : (Mixed.residual D P).1=D.1-(P.a*67+P.b*6) := by
    rw [t.contact.residual_eq]
    simp [fast,Cusp.slow,systemClass]
  rw [h]
  push_cast
  rw [← t.exact.fast,← t.exact.slow,← t.physical.2.1]
  simp only [Site.ell,Site.a,Site.b]
  ring
end

namespace Trial
variable {x : Site} {f : ℝ}

theorem coordinates (t : Trial j D P z x f) :
    (pair (Mixed.residual D P) ray:ℝ)=3*x.s ∧
    (pair (Mixed.residual D P) secondAxis:ℝ)=3*x.ell :=
  t.lattice.coordinates

theorem degree_eq (t : Trial j D P z x f) :
    ((Mixed.residual D P).1:ℝ)=5*x.ell+x.s+3*x.k :=
  t.lattice.degree_eq

theorem degrees (t : Trial j D P z x f) :
    fast.1 ≤ (Mixed.residual D P).1 ∧ Cusp.slow.1 ≤ (Mixed.residual D P).1 := by
  have b := t.numeric.box
  have p : (67:ℝ) ≤ (Mixed.residual D P).1 := by
    linarith only [t.degree_eq,b.large.2.1,b.size.small.1,b.residue.1]
  have h : (67:ℤ) ≤ (Mixed.residual D P).1 := by exact_mod_cast p
  exact ⟨h,le_trans (by decide : Cusp.slow.1 ≤ (67:ℤ)) h⟩
end Trial
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
