import EPIPaperIJetOrdinaryRank

/-! The binary system may have a kernel. Its evaluation rank, not the dimension of its source, controls the number of conditions recovered at a moving zero. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

open Polynomial

def taylorRead (y : K) (j : ℕ) : K[X] →ₗ[K] K := (lcoeff K j).comp (taylor y)

theorem taylor_separates {U : Submodule K K[X]} {y : K} (h : ordinaryAt U y) :
    Separate (fun j => (taylorRead y j).domRestrict U) := by
  intro v hv
  exact Subtype.ext (h v.val v.property ((shift_dvd y v.val _).mpr hv))

theorem binary_rank (p : V →ₗ[K] K[X]) [FiniteDimensional K V] {y : K}
    (h : ordinaryAt (range p) y) (k : ℕ) :
    finrank K (range ((readTo (taylorRead y) k).comp p)) =
      min (finrank K (range p)) k := by
  rw [LinearMap.range_comp,← LinearMap.range_domRestrict]
  exact (taylor_separates h).rank k

end
end EPI.MovingZero
