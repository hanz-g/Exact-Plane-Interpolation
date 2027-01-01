import EPIPaperIWeightedTopTerm

/-! Top restriction can be read before or after exceptional division. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w


namespace WeightChart
variable {S T : Type u} [CommRing S] [CommRing T]
variable {X : WeightChart S} {Y : WeightChart T} {q p a b w : ℕ} {ψ : S →+* T}

theorem read_last (hq : 0 < q) {g r : X.total}
    (h : g ∈ initialWeightIdeal X.x X.t q (q*a))
    (e : X.ρ X.x ^ (a+1) ∣ X.ρ g - X.ρ X.x ^ a * X.ρ r) :
    X.read hq h (Fin.last _) = X.red r := by
  obtain ⟨v,hv⟩ := grClass_onto X.x X.t (q*a) hq (classOf h)
  have l := X.param.top_congr X.nonzero hq v ((class_eq h v).mp hv.symm) e
  unfold read
  rw [← hv,X.param.coordinates_read]
  apply congrArg X.identify
  apply Ideal.Quotient.eq.mpr
  exact X.param.coeff_mem.mpr (by rw [map_sub]; exact l)

theorem divided_last (hq : 0 < q) {g d r : X.total}
    (h : g ∈ initialWeightIdeal X.x X.t q (q*a))
    (e : X.ρ (d*g) = X.ρ X.x ^ a * X.ρ r) :
    X.red d * X.read hq h (Fin.last _) = X.red r := by
  have h' := Ideal.mul_mem_left _ d h
  rw [← read_mul hq h' h (by rw [sub_self];exact Ideal.zero_mem _)]
  exact read_last hq h' (by rw [e,sub_self]; exact dvd_zero _)

end WeightChart
end
end EPI.Incidence.Coble.TwoWeights
