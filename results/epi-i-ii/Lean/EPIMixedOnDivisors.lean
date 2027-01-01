import EPIMixedResidualIdentities

/-! Pass both signs of the margin estimates to the actual signed residual divisor classes. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

variable {m c : ℝ}

theorem Chosen.links (h : Chosen (numbers D) P z m (euler D) c) :
    let T := residual D P
    let ef := fastLoss D P.a (floorSum P.b z)
    let es := slowLoss D P.a P.b (floorSum P.b z)
    euler T - euler D = ef + es ∧ pair T slow < ef + es ∧ ef+es < pair T fast - 1 ∧
    0 < es ∧ es < pair T slow ∧ 2*pair T slow < P.b ∧
    0 < ef ∧ ef < P.a ∧ P.a < pair T fast - 3 := by
  have a := h.margins
  obtain ⟨g,k,_⟩ := h.contact.pairs D
  have j : slowLoss D P.a P.b (floorSum P.b z) = (numbers D).es P z := by
    simp only [slowLoss,numbers,Data.es,mul_neg,sub_eq_add_neg]
  dsimp only
  rw [j,g,k]
  exact ⟨h.contact.deficits D,a.lower,a.upper,a.slow.1,a.slow.2,a.half,a.fast.1,a.fast.2,a.range⟩

def Gap (Q : Div) (m c : ℝ) : Prop :=
  (2 ≤ Kdot Q ∧ Kdot Q ≤ 49) ∧ c*ell0*m < |(euler Q:ℝ)|

theorem Chosen.gaps (h : Chosen (numbers D) P z m (euler D) c) :
    Gap (residual D P-fast) m c ∧ Gap (residual D P-slow) m c := by
  obtain ⟨a,b,k⟩ := h.contact.pairs D
  have lo : 13 ≤ Kdot (residual D P) := k.symm ▸ h.low
  have hi : Kdot (residual D P) ≤ 50 := k.symm ▸ h.high
  have r := FastCurve.numbers
  simp only [Prod.mk.injEq] at r
  have sub (X Y : Div) : Kdot (X-Y) = Kdot X - Kdot Y := by
    rw [Kdot,sub_eq_add_neg,pair_add,pair_neg]; rfl
  unfold Gap
  rw [euler_fast,euler_slow,sub,sub,Int.cast_add,Int.cast_sub,Int.cast_sub,Int.cast_one,
    h.contact.residual_euler D,a,b]
  exact ⟨⟨by omega,h.separated.1⟩,⟨by omega,h.separated.2⟩⟩

end
end EPI.Mixed
