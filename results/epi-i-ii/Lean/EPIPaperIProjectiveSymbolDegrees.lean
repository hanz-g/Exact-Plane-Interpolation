import EPIPaperIBoundedWeightedLayer
import EPIPaperIAllowedCoordinates

/-! A slot of quotient degree i has a representative of plane degree at
most d − i deg(X). If this bound is negative its class is zero. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open EPIPaperI.ActualInitialWeightIdeals Bridge MvPolynomial
universe u
variable {K A : Type u} [Field K] [CommRing A] [IsDomain A]
variable {σ : A →+* K} {x t g : Bin A} {q w m n d : ℕ}

variable (ι : K →+* A) (hι : ∀ k, σ (ι k) = k)
  (P : Parameter (MvPolynomial.map σ) t)
  (hx : MvPolynomial.map σ x ≠ 0) (dx : x.totalDegree ≤ (MvPolynomial.map σ x).totalDegree)
include hι P hx dx

theorem bounded_coordinates (hq : 0 < q) (dg : g.totalDegree ≤ d)
    (h : g ∈ initialWeightIdeal x t q w) :
    ∃ b : Fin (w/q+1) → Bin A,
      (∀ i, FitsDegree d (i.val * x.totalDegree) (b i)) ∧
      P.coordinates hx w hq (classOf h) = residuesAt x t (w/q+1) b := by
  have l := Nat.mod_add_div w q
  have r := Nat.mod_lt w hq
  obtain ⟨a,e,u⟩ := bounded_layer ι hι P hx dx hq dg h
    (m := w/q) (by omega) (by rw [Nat.mul_succ];omega)
  have c : classOf h = grClass x t q w a := by
    apply (class_eq h a).mpr
    change g - (∑ i, a i * (x^i.val * t^(w-q*i.val))) ∈ _
    rw [layer_remainder,← show w-q*(w/q) = w%q by omega]
    exact u
  exact ⟨a,e,by rw [c,P.coordinates_read]⟩

end
end EPI.Incidence.Coble.TwoWeights
