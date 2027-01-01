import EPIPaperIScalarPencilComparison

/-! The order directly detects whether the two marked orbits are the same. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart
variable (S : Type*) [Field S] [Algebra K S]


variable {S}

theorem orbit_test {i : ℕ} {u : Kˣ} (l : i ≤ 1)
    (h : AtOrder i (overGerm S hq (by decide) p (single q (-u⁻¹)))) :
    i = 1 ↔ cl q p = cl q u := by
  have t : X ∣ overGerm S hq (by decide) p (single q (-u⁻¹)) ↔ cl q p = cl q u := by
    rw [X_dvd_iff,over_constant,atValue,
      map_eq_zero_iff _ (algebraMap K S).injective,block_zero]
  rw [← t]
  exact ⟨fun e => h.positive (by omega),fun b => by
    by_contra f
    have g : i+1=1 := by omega
    exact h.strict (by rwa [g,pow_one])⟩

end
end EPI.Elliptic.TateLine
