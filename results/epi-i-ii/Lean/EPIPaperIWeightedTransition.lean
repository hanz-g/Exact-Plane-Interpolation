import EPIPaperIWeightedAffineExpansion
import EPIPaperIWeightedStrictTransform

/-! One overlap law for the actual graded pieces. Multiplication by d
records the line bundle factor when the section is divided on a chart.
The coordinate assertion is independent of the chosen lift v. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

variable {R : Type*} [CommRing R] {X T F : R} {c z : A}

theorem map_shift (φ : R →+* A) (u s : R) {m : ℕ} (v : Fin m → R) (i : Fin m) :
    φ (shift u s v i) = shift (φ u) (φ s) (φ ∘ v) i := by
  simp only [shift,entry,map_sum,map_mul,map_pow,map_natCast,Function.comp_apply]

theorem map_weighted (φ : R →+* A) (e : φ T = t)
    (eq : φ X = c*x + t^q*z) (hq : 0 < q) (w : ℕ) (v : Fin (w/q+1) → R) :
    φ (weightedSum X T q w v) = weightedSum x t q w (shift c z (φ ∘ v)) := by
  rw [← weighted_change x t c z hq w]
  change φ (∑ i, v i * (X^i.val*T^(w-q*i.val))) =
    ∑ i, (φ ∘ v) i * ((c*x+t^q*z)^i.val*t^(w-q*i.val))
  simp only [map_sum,map_mul,map_pow,e,eq,Function.comp_apply]

theorem chart_read [IsDomain A] [IsDomain B] (P : Parameter ρ t) (hx : ρ x ≠ 0)
    (φ : R →+* A) (e : φ T = t) (eq : φ X = c*x + t^q*z)
    (f : φ F = d*g) (hq : 0 < q)
    (h : F ∈ initialWeightIdeal X T q w) (hg : g ∈ initialWeightIdeal x t q w)
    (v : Fin (w/q+1) → R) (co : classOf h = grClass X T q w v) :
    d • P.coordinates hx w hq (classOf hg) =
      residuesAt x t (w/q+1) (shift c z (φ ∘ v)) := by
  have l := initialWeightIdeal_le_of_coordinate_change q (w+1) eq
    (map_weight φ e ((class_eq h v).mp co))
  rw [map_sub,f,map_weighted φ e eq hq w v] at l
  have r := (class_eq (Ideal.mul_mem_left _ d hg) _).mpr l
  have a : d • classOf hg = grClass x t q w (shift c z (φ ∘ v)) := r
  rw [← map_smul,a,P.coordinates_read hx w hq]

end
end EPI.Incidence.Coble.TwoWeights
