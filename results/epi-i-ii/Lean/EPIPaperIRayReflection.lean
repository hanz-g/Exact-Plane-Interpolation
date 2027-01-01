import EPIPaperIRayArc

/-! Reflection varies continuously, fixes precisely the critical pairs, and preserves normalized fibres. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Pencil
variable (F : Pencil V) {p : V × ℝ} {u w : V} {a t : ℝ}

theorem fixed_iff (r : F.sq F.L ≠ 0) (p : V × ℝ) :
    F.reflected p = p ↔ F.J F.L p.1 = 0 := by
  rw [reflected,slide_eq,jump,div_eq_zero_iff]
  simp [r]

theorem reflection_cont : Continuous F.reflected := by
  have c : Continuous F.jump :=
    (continuous_const.mul ((F.J F.L).continuous.comp continuous_fst)).div_const _
  exact (continuous_fst.add (c.smul continuous_const)).prodMk (continuous_snd.sub c)

theorem mirror (p : V × ℝ) :
    (F.reflected p).1 = p.1 - (2*F.J p.1 F.L / F.sq F.L) • F.L := by
  simp only [reflected,slide,jump,F.sym F.L p.1,neg_mul,neg_div,neg_smul,sub_eq_add_neg]

theorem exchange (r : F.sq F.L ≠ 0) (p : V × ℝ) :
    F.J F.L (F.reflected p).1 = -F.J F.L p.1 := by
  rw [F.mirror,map_sub,map_smul,smul_eq_mul,F.sym p.1 F.L]
  change F.J F.L p.1 - _ * F.sq F.L = _
  rw [div_mul_cancel₀ _ r]
  ring

theorem twice (r : F.sq F.L ≠ 0) : Function.Involutive F.reflected := by
  intro p
  have j : F.jump (F.reflected p) = - F.jump p := by
    rw [jump,F.exchange r,jump,mul_neg,neg_div]
  change F.slide _ _ = _
  rw [j]
  simp [reflected,slide,sub_eq_add_neg,add_assoc]

end Pencil

end
end EPI.RayPair
