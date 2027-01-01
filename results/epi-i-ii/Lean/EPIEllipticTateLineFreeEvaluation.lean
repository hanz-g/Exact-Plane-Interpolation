import EPIEllipticTateLinePoints

/-! Every positive multiplier in degree at least two admits a section avoiding a specified point. This proves surjectivity of evaluation without any series uniqueness assumption. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K]

variable [Infinite (Point q)]


theorem nonvanishing (c u : Kˣ) (h : 2 ≤ d) :
    ∃ f : Space q c d, value hq (by omega) u f ≠ 0 := by
  induction d, h using Nat.le_induction generalizing c with
  | base =>
    obtain ⟨b,j,k⟩ := pair_avoid hq c u
    rw [show c = b*(c/b) by rw [mul_div_cancel]]
    refine ⟨product (single q b) (single q (c/b)),?_⟩
    rw [value_product (d:=1) (e:=1) hq (by decide) (by decide)]
    exact mul_ne_zero j k
  | succ i h ih =>
    obtain ⟨b,j,_⟩ := pair_avoid hq c u
    obtain ⟨f,k⟩ := ih (c/b)
    rw [show c = c/b*b by rw [div_mul_cancel]]
    refine ⟨product f (single q b),?_⟩
    rw [value_product (d:=i) (e:=1) hq (by omega) (by decide)]
    exact mul_ne_zero k j

theorem evaluation_onto (c u : Kˣ) (h : 2 ≤ d) :
    Function.Surjective (value (c:=c) hq (d:=d) (by omega) u) := by
  obtain ⟨f,k⟩ := nonvanishing hq c u h
  intro x
  refine ⟨(x/value hq (by omega) u f) • f,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ k]

end
end EPI.Elliptic.TateLine
