import EPIEllipticSpeedFromBelow

/-! One pair of honest integer weights realizes the whole real-speed profile on both powers. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)
open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
open scoped LaurentSeries
variable {K : Type*} [Field K] {D : Coble.Div} {a : ℤ} {z : ℝ} {n : ℕ}

variable {b : ℕ} {m : ℝ}
open Finset

theorem quotient_rat {v : ℚ} (hv : 0 < (v:ℝ)) (a : ℤ) (b j : ℕ) (h : j ≤ b) :
    TwoWeights.order v.num.toNat v.den b a.toNat j = (quotientLength a b v j).toNat := by
  have e : (v.num.toNat:ℝ)/v.den = (v:ℝ) := by
    have u := Rat.num_pos.mpr (show 0 < v by exact_mod_cast hv)
    rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg u.le]
  rw [quotientLength,← e,← Nat.cast_sub h,div_mul_eq_mul_div,← Nat.cast_mul,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_ediv,TwoWeights.order]
  generalize v.num.toNat * (b-j) / v.den = c
  omega

theorem RangeData.encode (h : RangeData D m a b z) :
    ∃ v : ℚ, (v:ℝ) ≤ z ∧ RangeData D m a b v ∧
      loss a (numbers D).x b v = loss a (numbers D).x b z ∧
      ∀ j ≤ b, TwoWeights.order v.num.toNat v.den b a.toNat j = (quotientLength a b z j).toNat := by
  obtain ⟨v,p,g,f⟩ := floors_from_below b h.pos
  have w : ∀ j ≤ b, quotientLength a b v j = quotientLength a b z j := by
    intro j le
    rw [quotientLength,quotientLength,← Nat.cast_sub le,f _ (Nat.sub_le _ _)]
  have k : loss a (numbers D).x b v = loss a (numbers D).x b z := by
    have s := manuscript_loss a (numbers D).x b v
    rw [sum_congr (s₂:=range b) (g:=quotientLength a b z) rfl
      (fun j t => w j (mem_range.mp t).le)] at s
    linarith only [s,manuscript_loss a (numbers D).x b z]
  refine ⟨v,g,⟨h.cap,p,g.trans h.speed,h.gap.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg b)) _),
    k.symm ▸ h.low,k.symm ▸ h.high⟩,k,fun j t => ?_⟩
  rw [quotient_rat p a b j t,w j t]

end
end EPI.Elliptic
