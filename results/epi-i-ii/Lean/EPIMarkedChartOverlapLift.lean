import EPIMovingOverlapError
import EPIPaperICentralJetSpaces

/-! Every map out of the finite exceptional thickening in the
second chart factors through the overlap, provided that the
omitted point is off the tangent cone. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {B : Type w} [CommRing B]

open PlaneBlowup


attribute [local instance 2100] Field.toCommRing
open MarkedCharts
namespace CentralJets
variable {v : Ten → K × K} {A : Div} {f : Bin K} {n m : ℕ}
  (U : Actual v A f) (l : Ten)

def Avoids (v : Ten → K × K) (A : Div) (f : Bin K) (l : Ten) : Prop :=
  IsUnit (constantCoeff (chartEq v A f l 1))

abbrev localMap (v : Ten → K × K) (A : Div) (f : Bin K) (l : Ten) (i : Fin 2) :=
  (res (chartEq v A f l i)).toRingHom

include U in
theorem overlap_lift (h : Avoids v A f l) (π : Coord (chartEq v A f l 1) →+* B)
    (hn : π (res _ (X 0 ^ n)) = 0) :
    ∃ ρ : Coord (chartEq v A f l 0) →+* B, ρ (res _ (X 0 ^ n)) = 0 ∧
      ChartOverlap (ρ.comp (localMap v A f l 0)) (π.comp (localMap v A f l 1)) := by
  let ψ := π.comp (localMap v A f l 1)
  have hz : ψ (chartEq v A f l 1) = 0 := by
    change π (res _ _)=0
    rw [res_zero.mpr (dvd_refl _),map_zero]
  have hn' : ψ (X 0) ^ n = 0 := by rw [← map_pow]; exact hn
  have hu := slope_invertible h ψ hz ⟨n,hn'⟩
  let φ := eval₂Hom (ψ.comp C) ![ψ (X 0) * ψ (X 1), (↑hu.unit⁻¹ : B)]
  have e : ChartOverlap φ ψ := by
    refine ⟨fun _ => eval₂Hom_C ..,?_,?_⟩
    · exact eval₂Hom_X' _ _ _
    · unfold φ
      rw [eval₂Hom_X']
      exact hu.val_inv_mul
  have he : φ (chartEq v A f l 0) = 0 := by
    apply (hu.pow (ordersOf A l)).mul_right_cancel
    rw [zero_mul,chartEq,e.strict_transition (U.order l).1]
    exact hz
  let ρ : Coord (chartEq v A f l 0) →+* B :=
    Ideal.Quotient.lift _ φ (fun g hg => by
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul,he,zero_mul])
  refine ⟨ρ,?_,e⟩
  change φ (X 0 ^ n) = 0
  rw [map_pow,e.radius,mul_pow,hn',zero_mul]

theorem trace_agrees {ρ : Coord (chartEq v A f l 0) →+* B} {π : Coord (chartEq v A f l 1) →+* B}
    (h : ChartOverlap (ρ.comp (localMap v A f l 0)) (π.comp (localMap v A f l 1)))
    (g : Coord f) : ρ (trace U l 0 _ rfl g) = π (trace U l 1 _ rfl g) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective g
  exact h.same_blow (v l) p

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
