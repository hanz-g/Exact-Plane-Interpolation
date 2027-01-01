import EPIPaperIWeightChartRestriction

/-! Only a congruence up to the next weight is required for a transition.
This applies to lifts of sections over a finite Artin base. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w


namespace WeightChart
variable {S T : Type u} [CommRing S] [CommRing T]
variable {X : WeightChart S} {Y : WeightChart T} {q p a b w : ℕ} {ψ : S →+* T}

theorem read_mul (hq : 0 < q) {f g d : X.total}
    (hf : f ∈ initialWeightIdeal X.x X.t q w) (hg : g ∈ initialWeightIdeal X.x X.t q w)
    (e : f-d*g ∈ initialWeightIdeal X.x X.t q (w+1)) (j : Fin (w/q+1)) :
    X.read hq hf j = X.red d * X.read hq hg j := by
  have c : classOf hf = d • classOf hg := by
    exact (Subtype.ext_iff.trans (Submodule.Quotient.eq _)).mpr e
  simp only [read, Function.comp_apply, c, map_smul, Pi.smul_apply]
  change X.identify (Ideal.Quotient.mk (baseCurve X.x X.t) d * _) = _
  exact map_mul X.identify _ _

theorem transition_mod (E : X.Over Y ψ q) (hq : 0 < q)
    {F : X.total} {g d : Y.total}
    (f : E.φ F - d*g ∈ initialWeightIdeal Y.x Y.t q (w+1))
    (h : F ∈ initialWeightIdeal X.x X.t q w) (hg : g ∈ initialWeightIdeal Y.x Y.t q w)
    (j : Fin (w/q+1)) :
    Y.red d * Y.read hq hg j = shift (Y.red E.u) (Y.red E.z) (ψ ∘ X.read hq h) j := by
  have hf := initialWeightIdeal_le_of_coordinate_change q w E.eq (map_weight E.φ E.base h)
  have m := transition E hq (one_mul _).symm h hf j
  rw [map_one, one_mul, read_mul hq hf hg f] at m
  exact m

end WeightChart
end
end EPI.Incidence.Coble.TwoWeights
