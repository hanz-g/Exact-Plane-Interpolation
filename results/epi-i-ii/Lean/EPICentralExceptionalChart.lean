import EPIExceptionalScalarRows

/-! On the central curve the same reduction works for every set
of jet representatives, whether or not an arc is supplied. -/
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
open MarkedCharts MarkedSlice

theorem ChartOverlap.same_polar {φ ψ : Bin K →+* B} (h : ChartOverlap φ ψ) (g : Bin K) :
    φ (polarMap 0 g) = ψ (polarMap 1 g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [polarMap_C,polarMap_C,h.same]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    simp only [map_mul,hf,polarMap_X,h.radius]
    fin_cases i
    · simp [PlaneBlowup.ray]
    · simp [PlaneBlowup.ray,mul_assoc,mul_comm (ψ (X 1)),h.inverse]

namespace CentralJets

theorem jet_compatible {d : ℕ} (z : Column d → K) :
    Compatible d (jetCorrection 0 d z) (jetCorrection 1 d z) := by
  intro S _ φ ψ h
  let g := Seam.unpack z
  have e : Seam.pack d g = z := Seam.pack_unpack _
  have r (i : Fin 2) : jetCorrection i d z = polarMap i g - X 0 ^ d * PlaneBlowup.cut i d g :=
    e ▸ (correction_calc i d g).symm
  rw [r,r,map_sub,map_sub,map_mul,map_mul,map_pow,map_pow,h.radius,mul_pow,h.same_polar]
  refine ⟨ψ (X 1)^d * φ (PlaneBlowup.cut 0 d g) - ψ (PlaneBlowup.cut 1 d g),?_⟩
  ring

variable {v : Ten → K × K} {A : Div} {f : Bin K} {m : ℕ}
  (U : Actual v A f) (D : Div) (l : Ten) (z : TestRow A → K)

theorem one_implies_two (h : Avoids v A f l) :
    localTest U D l 0 _ rfl (correction z l 0) m ≤
      localTest U D l 1 _ rfl (correction z l 1) m := by
  intro u e j
  exact Ideal.mem_span_singleton.mpr (detect U l rfl rfl h
    (jet_compatible (d := ordersOf A l) (fun i => z ⟨l,i⟩))
    (n := ordersOf D l) u (fun i => Ideal.mem_span_singleton.mp (e i)) j)

theorem charts_one (h : ∀ l, Avoids v A f l) (m : ℕ) :
    charts U D z m = ⨅ l : Ten, localTest U D l 0 _ rfl (correction z l 0) m := by
  apply iInf_congr
  intro j
  apply le_antisymm (iInf_le _ 0)
  refine le_iInf fun i => ?_
  fin_cases i
  · exact le_rfl
  · exact one_implies_two U D j z (h j)

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
