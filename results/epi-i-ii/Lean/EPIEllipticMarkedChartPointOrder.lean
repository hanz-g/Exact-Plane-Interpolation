import EPIEllipticMarkedChartPencilJet

/-! An unramified change of formal parameter preserves the multiplicity zero or one of a marked section. This works for unrelated coefficient fields. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

theorem AtOrder.unit_mul (h : AtOrder d a) (k : IsUnit b) : AtOrder d (b*a) := by
  simpa only [zero_add] using (order_zero.mpr k).mul h

theorem AtOrder.rebase {K : Type*} [Field K] {f : PowerSeries K}
    (h : AtOrder d f) (l : d ≤ 1) (φ : PowerSeries K →+* PowerSeries S)
    (v : X ∣ φ X) (w : φ X ∣ X) : AtOrder d (φ f) := by
  obtain ⟨t,k,rfl⟩ := h
  rw [map_mul,map_pow]
  have g : AtOrder 1 (φ X) := by
    apply order_of_dvd (by rwa [pow_one])
    intro j
    have y := X_pow_dvd_iff.mp (j.trans w) 1 (by decide)
    simp at y
  rw [mul_comm]
  apply AtOrder.unit_mul _ (k.map φ)
  interval_cases d
  · rw [pow_zero,order_zero];exact isUnit_one
  · rw [pow_one];exact g

end
end EPI.Elliptic.MarkedChart
