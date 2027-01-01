import EPIMixedTranslateRay

/-! A direct numerical certificate for each residual, with no search over prime divisors. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

local notation "sqD" => EPI.Incidence.Coble.norm
open Module
variable {K : Type*} [Field K] {v : Ten → K × K} {Q : Div}

theorem moved_square (Q : Div) :
    sqD (moved Q) = sqD (projection Q) - 202 * pair Q ray := by
  have u := Cusp.primitive.toNull
  have n : pair ray ray = 0 := u.square
  have k : pair canonical ray = 0 := (commute _ _).trans u.orth
  simp only [moved,sub_eq_add_neg,EPI.Incidence.Coble.norm,
    pair_add,add_pair,pair_neg,neg_pair,pair_scale,scale_pair,n,commute ray (projection Q)]
  rw [show pair (projection Q) ray = pair Q ray by
    rw [projection,pair_add,pair_scale,k,mul_zero,add_zero]]
  ring

theorem adjoint_square (Q : Div) :
    sqD (Q-canonical) = sqD (projection Q) - (Kdot Q+1)^2 := by
  rw [projected_square,sub_eq_add_neg,norm_add,norm_neg,neg_pair,
    show sqD canonical = -1 from canonical_square]
  unfold Kdot
  ring

theorem SurfaceTest.surplus [IsAlgClosed K] (s : SurfaceTest v) (u : Nonnegative Q)
    (lo : 2 ≤ Kdot Q) (hi : Kdot Q ≤ 49) (d : 1662 < Q.1)
    (e : 3750 < euler Q) (w : 101*pair Q ray ≤ euler Q) :
    (finrank K (sections v Q):ℤ) = euler Q := by
  have k : sqD (projection Q) ≥ 2*euler Q+4 := by
    rw [projected_square,euler]
    have : 4 ≤ Kdot Q ^ 2 := by nlinarith
    omega
  have j : 7500 < sqD (projection Q) := by omega
  have a : 1515 < (projection Q).1 := by rw [projection_degree]; omega
  have h : Future (projection Q) := ⟨by omega,by omega⟩
  have t : Future (moved Q) := by
    constructor
    · change 0 < (projection Q).1 - ((101:ℤ) • ray).1
      rw [show ((101:ℤ) • ray).1 = 1515 by decide +kernel]
      omega
    · rw [moved_square]
      omega
  apply adjoint_sections s.marks u _ (s.test lo hi h j t)
  rw [adjoint_square]
  nlinarith

theorem SurfaceTest.empty (s : SurfaceTest v)
    (lo : 2 ≤ Kdot Q) (hi : Kdot Q ≤ 49) (d : 0 < Q.1)
    (e : euler Q < -1250) : finrank K (sections v Q) = 0 := by
  by_contra! t
  have g : Effective v Q := by
    obtain ⟨f,u,b⟩ := (Submodule.ne_bot_iff _).mp
      (mt Submodule.finrank_eq_zero.mpr t)
    exact ⟨d.le,f,u,b⟩
  have b := (s.strict g (fun x => by rw [x] at d; exact (lt_irrefl _) d)).2
  rw [projected_square] at b
  have : Kdot Q ^ 2 ≤ 49^2 := by nlinarith
  unfold euler at e
  omega

end
end EPI.Mixed
