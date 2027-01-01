import EPIMixedAdjointVanishing
import EPIMixedCauchy

/-! A single translation by 101 F handles all low canonical intersections at once. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

local notation "sqD" => EPI.Incidence.Coble.norm
variable {K : Type*} [Field K] {v : Ten → K × K} {Q R : Div}

structure SurfaceTest (v : Ten → K × K) : Prop where
  marks : Function.Injective v
  strict : StrictBound v
  exclude : ∀ ⦃a n⦄, Component v a → projection a = (n:ℕ) • ray → Kdot a ≤ 0

def moved (Q : Div) := projection Q - (101:ℤ) • ray

theorem adjoint_pair (Q R : Div) :
    pair (Q-canonical) R = pair (projection Q) (projection R) - (Kdot Q + 1)*Kdot R := by
  rw [sub_eq_add_neg,pair_add,pair_neg,
    show projection R = R + Kdot R • canonical from rfl,add_pair,scale_pair,
    ← Kdot,orthogonal,mul_zero,add_zero,projection,pair_add,pair_scale,
    commute canonical R]
  unfold Kdot
  ring

theorem hits {X Y : Div} (h : Future X) (t : 0 < sqD X) (g : Future Y) :
    0 < pair X Y := by
  refine (h.pairing g).lt_of_ne ?_
  intro p
  have a := lagrange X Y
  rw [← p,mul_zero] at a
  have b := mul_pos (pow_pos g.1 2) t
  have z := mul_nonneg (sq_nonneg X.1) g.2
  have w : 0 ≤ ∑ i, (X.1*Y.2 i-Y.1*X.2 i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  omega

theorem SurfaceTest.positive [IsAlgClosed K] (s : SurfaceTest v) (q : Component v R)
    (lo : 2 ≤ Kdot Q) (hi : Kdot Q ≤ 49) (h : Future (projection Q))
    (b : 7500 < sqD (projection Q)) (t : Future (moved Q)) :
    0 < pair (Q-canonical) R := by
  have y := s.strict.component q
  rw [adjoint_pair,sub_pos]
  by_cases z : 0 < Kdot R
  · rcases lt_or_ge (Kdot R) 3 with l|l
    · have k : 0 < pair ray (projection R) := by
        refine (Cusp.primitive.toNull.future.pairing y).lt_of_ne ?_
        intro p
        obtain ⟨j,u,r⟩ := Cusp.primitive.coordinate y p.symm
        rw [← Int.toNat_of_nonneg u.le,natCast_zsmul] at r
        exact z.not_ge (s.exclude q r)
      have a := t.pairing y
      rw [moved,sub_eq_add_neg,pair_add,pair_neg,pair_scale] at a
      have v := mul_le_mul (show Kdot Q + 1 ≤ 50 by omega)
        (show Kdot R ≤ 2 by omega) z.le (by decide)
      omega
    · apply large_intersection h y b (by omega) l
      rw [projected_square]
      have := q.adjunction s.marks
      omega
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
      (hits h (by omega) y)

theorem SurfaceTest.test [IsAlgClosed K] (s : SurfaceTest v)
    (lo : 2 ≤ Kdot Q) (hi : Kdot Q ≤ 49) (h : Future (projection Q))
    (b : 7500 < sqD (projection Q)) (t : Future (moved Q)) :
    NonnegativeIntersections v (Q-canonical) := by
  intro R r
  exact r.induction (P:=fun A => 0 ≤ pair (Q-canonical) A)
    (by simp [pair]) (fun _ g => (s.positive g lo hi h b t).le)
    (fun _ _ i j => by rw [add_pair]; exact add_nonneg i j)

end
end EPI.Mixed
