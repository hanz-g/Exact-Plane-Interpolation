import EPIPaperICommonPellTransport

/-! A sum of squares and the irrationality obstruction to tangency at the rim -/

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
/-! An integral supporting hyperplane cannot be tangent at a rational cosine -/
open EPI.Tail (r)
namespace Tangency

theorem irrational_root : Irrational r := by
  apply irrational_sqrt_ofNat_iff.mpr
  norm_num

theorem rational_cosine (j : Row) : ∃ c : ℚ, 0 < c ∧ (c:ℝ)=j.cosine := by
  cases j
  · exact ⟨1-0.000003^2/2,by norm_num,by norm_num [Row.cosine,Row.rho]⟩
  · exact ⟨1-0.000425^2/2,by norm_num,by norm_num [Row.cosine,Row.rho]⟩

theorem irrational_contact (c : ℚ) (p : 0 < c) (h : 0 < d)
    {S : ℤ} (a : 0 < S) (N : ℤ) :
    (1-(c:ℝ)^2)*((N:ℝ)-10*((S:ℝ)/10)^2) ≠
      ((d:ℝ)-c*(r*((S:ℝ)/10)))^2 := by
  intro e
  have t : 0 < 2*c*d*(S/10:ℚ) := by positivity
  have b := (irrational_root.ratCast_mul t.ne').ne_rat
    ((d:ℚ)^2+10*(S/10:ℚ)^2-(1-c^2)*N)
  apply b
  push_cast
  linear_combination e+(c*(S/10))^2*EPI.Tail.square

theorem no_contact (h : 0 < d) {m : Ten → ℤ} (a : 0 < Effective.Ten.total m) (j : Row) :
    (1-j.cosine^2)*Effective.Ten.mass m ≠
      ((d:ℝ)-j.cosine*Effective.Ten.projection m)^2 := by
  obtain ⟨c,l,e⟩ := rational_cosine j
  have z : ((∑ i,m i^2:ℤ):ℝ) = (Effective.Ten.norm m)^2 := by
    rw [Effective.Ten.norm_sq]
    push_cast
    rfl
  have t := irrational_contact c l h a (∑ i,m i^2)
  rw [z,e] at t
  exact t
end Tangency
end

section
/-! Two sums of squares for a hyperplane meeting a closed spherical cap -/
open EPI.Tail (r)
namespace Tangency
variable {w : Ten → ℝ} {m : Ten → ℤ} {D : ℝ}

theorem residual (h : RealCap j w) (e : (∑ i, w i*(m i:ℝ)) = D)
    (a b c : ℝ) :
    0 ≤ a^2*Effective.Ten.norm m^2+b^2+c^2-2*a*b*D+
      2*a*c*Effective.Ten.projection m-2*b*c*((∑ i,w i)/r) := by
  have g : 0 ≤ ∑ i, (a*(m i:ℝ)-b*w i+c/r)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have y (i : Ten) : (a*(m i:ℝ)-b*w i+c/r)^2 =
      a^2*(m i:ℝ)^2+b^2*w i^2+c^2/r^2-2*a*b*(w i*(m i:ℝ))+
        2*a*c*((m i:ℝ)/r)-2*b*c*(w i/r) := by ring
  simp only [y,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← sum_div,← Effective.Ten.norm_sq,
    h.2.1,e,EPI.Tail.square] at g
  rw [← Effective.Ten.projected,Effective.Ten.total,Int.cast_sum]
  linarith only [g]

theorem lower_norm (h : RealCap j w) (e : (∑ i, w i*(m i:ℝ)) = D) :
    D^2 ≤ Effective.Ten.norm m^2 := by
  linarith only [residual h e 1 D 0]

theorem support_identity (c d p n : ℝ) :
    let a := 1-c^2
    let b := d-c*p
    let f := c*d-p
    a^2*n+b^2+f^2-2*a*b*d+2*a*f*p-2*b*f*c =
      a*(a*(n-p^2)-b^2) := by dsimp;ring

theorem tangent (h : RealCap j w) (e : (∑ i, w i*(m i:ℝ)) = D)
    (l : 0 < D) (u : Effective.Ten.projection m ≤ D*j.cosine) :
    (D-j.cosine*Effective.Ten.projection m)^2 ≤ (1-j.cosine^2)*Effective.Ten.mass m := by
  have a : 0 < 1-j.cosine^2 := by cases j <;> norm_num [Row.cosine,Row.rho]
  have f : 0 ≤ j.cosine*D-Effective.Ten.projection m := by linarith only [u]
  have b : 0 < D-j.cosine*Effective.Ten.projection m := by
    linarith only [mul_nonneg j.cosine_pos.le f,mul_pos a l]
  have t := mul_le_mul_of_nonneg_left ((le_div_iff₀ root_pos).mpr h.weight)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) b.le) f)
  have g := residual h e (1-j.cosine^2)
    (b := D-j.cosine*Effective.Ten.projection m) (c := j.cosine*D-Effective.Ten.projection m)
  rw [Effective.Ten.pythagoras,← sub_nonneg,← mul_nonneg_iff_of_pos_left a,
    ← support_identity]
  linarith only [t,g]
end Tangency
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
