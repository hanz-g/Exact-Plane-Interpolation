import EPI.SexticRaySites

/-! Ranks after subtraction of the joining line. Two additional distinct
simple point evaluations detect the entire residual cubic. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

variable [CharZero K]

theorem residual_double (h : f ∈ ordinary K 2 2 0) : f = 0 := by
  obtain ⟨d,h,_,l⟩ := ordinary_iff.mp h
  apply double_conic (q:=first K) (r:=middle K) (s:=last K) _ _ _ d h (l 0) (l 2) (l 3)
  all_goals norm_num [area,A,first,middle,last]

theorem residual_simple (h : f ∈ ordinary K 2 1 1) : f = 0 := by
  obtain ⟨d,h,b,l⟩ := ordinary_iff.mp h
  rw [pow_one] at h b
  apply ordinary_conic (q:=first K) (r:=middle K) (s:=last K) _ _ _ _ d h b (l 0) (l 1) (l 2) (l 3)
  all_goals norm_num [area,A,B,first,middle,last]

theorem residual_cubic (h : f ∈ ordinary K 3 2 1)
    (u : f ∈ markedIdeal (atTime (A K) (middle K) 2))
    (v : f ∈ markedIdeal (atTime (A K) (last K) 2)) : f = 0 := by
  obtain ⟨d,h,b,l⟩ := ordinary_iff.mp h
  rw [pow_one] at b
  apply ray_cubic (q:=first K) (r:=middle K) (s:=last K) _ _ _ _ _ _
    d h (l 0) (l 1) (l 2) u (l 3) v b
  all_goals norm_num [area,A,B,first,middle,last,atTime]

end Sextic

end
end EPI.Quartet
