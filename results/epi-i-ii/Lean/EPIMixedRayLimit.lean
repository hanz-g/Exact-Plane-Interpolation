import EPIMixedLatticeLimits
import EPIMixedResidualTest

/-! All coordinates of both residuals grow and the intersection with F is sublinear. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}

variable {p : ι → Powers}

def RayLimit (l : Filter ι) (q : ι → Div) (m : ι → ℝ) :=
  Along l q m (5*ell0) (fun j => ell0/3*ray.2 j)

theorem Along.residual_limit (h : Along l q m r (fun _ => 1)) (g : Near l p m) :
    RayLimit l (fun i => residual (q i) (p i)) m := by
  have a := (h.remove fast g.a).remove slow g.b
  have b : ∀ᶠ i in l, residual (q i) (p i) = q i - (p i).a • fast - (p i).b • slow := by
    filter_upwards [h.data.contact g] with i c
    rw [c.residual_eq,sub_sub]
  have t : r - α*fast.1 - β*slow.1 = 5*ell0 := by
    simp [fast,slow,systemClass,α,β,ell0]
    ring
  have w : (fun j => 1 - α*fast.2 j - β*slow.2 j) = (fun j => ell0/3*ray.2 j) := by
    funext j
    by_cases e : j=0 <;> simp [e,fast,slow,ray,systemClass,α,β,ell0] <;> ring
  rw [t,w] at a
  refine ⟨h.grows,a.deg.congr' ?_,fun j => (a.mark j).congr' ?_⟩ <;>
    filter_upwards [b] with i e <;> rw [e]

theorem RayLimit.inter (g : RayLimit l q m) :
    Tendsto (fun i => pair (q i) ray / m i) l (𝓝 0) := by
  unfold RayLimit at g
  convert g.pairs ray using 2
  simp [ray,systemClass,Ten,Fin.sum_univ_succ]
  ring

theorem RayLimit.size (g : RayLimit l q m) :
    ∀ᶠ i in l, Nonnegative (q i) ∧ 1662 < (q i).1 := by
  unfold RayLimit at g
  have a : ∀ᶠ i in l, ∀ j, 0 ≤ (q i).2 j := by
    apply eventually_all.mpr
    intro j
    have v : 0 < (ray.2 j:ℝ) := by
      by_cases t : j=0 <;> simp [ray,systemClass,t]
    have w := scale_grows (g.mark j) (mul_pos (by linarith [ell_pos]) v) g.grows
    filter_upwards [w.eventually (eventually_ge_atTop 0)] with i u
    exact_mod_cast u
  have d := scale_grows g.deg (by linarith [ell_pos]) g.grows
  filter_upwards [a,d.eventually (eventually_gt_atTop 1662)] with i u v
  have t : 1662 < (q i).1 := by exact_mod_cast v
  exact ⟨⟨by omega,u⟩,t⟩

theorem RayLimit.fixed (g : RayLimit l q m) (A : Div) :
    RayLimit l (fun i => q i-A) m := Along.fixed g A

end
end EPI.Mixed
