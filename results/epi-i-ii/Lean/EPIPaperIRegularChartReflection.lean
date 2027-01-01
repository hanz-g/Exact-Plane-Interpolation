import EPIPaperIWeightChartCongruence

/-! A single chart with an injective restriction on the divisor detects
a symbol. Its exceptional factor in the slope can have zeros. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w


theorem shift_scale {A : Type*} [CommRing A] {m : ℕ} (c z : A)
    (v : Fin m → A) (j : Fin m) :
    shift c z v j = c^j.val * shift 1 z v j := by
  simp only [shift,entry,one_pow,one_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ac_rfl

theorem shift_inj {A : Type*} [CommRing A] {m : ℕ} {c : A} (hc : IsLeftRegular c)
    (z : A) : Function.Injective (shift (m:=m+1) c z) := by
  intro u v h
  apply (shift_equiv 1 z m).injective
  funext j
  have e := congrFun h j
  rw [shift_scale,shift_scale c z v] at e
  exact (hc.pow j.val) e

namespace WeightChart
variable {S T : Type u} [CommRing S] [CommRing T]
variable {X : WeightChart S} {Y : WeightChart T} {q p a b w : ℕ} {ψ : S →+* T}

theorem reflect_weight (E : X.Over Y ψ q) (hq : 0 < q)
    (inj : Function.Injective ψ) (reg : IsLeftRegular (Y.red E.u))
    {F : X.total} (h : F ∈ initialWeightIdeal X.x X.t q w)
    (lift : E.φ F ∈ initialWeightIdeal Y.x Y.t q (w+1)) :
    F ∈ initialWeightIdeal X.x X.t q (w+1) := by
  have hf := initialWeightIdeal_le_of_coordinate_change q w E.eq (map_weight E.φ E.base h)
  have m : shift (Y.red E.u) (Y.red E.z) (ψ ∘ X.read hq h) = shift (Y.red E.u) (Y.red E.z) (0 : Fin (w/q+1) → T) := by
    funext j
    rw [← transition E hq (one_mul _).symm h hf, (Y.read_zero hq hf).mpr lift]
    simp [shift]
  have v := shift_inj reg (Y.red E.z) m
  apply (X.read_zero hq h).mp
  funext j
  exact inj ((congrFun v j).trans (map_zero ψ).symm)

end WeightChart
end
end EPI.Incidence.Coble.TwoWeights
