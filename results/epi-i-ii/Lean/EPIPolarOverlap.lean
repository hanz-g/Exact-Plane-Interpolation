import EPIExceptionalSlopeUnit

/-! Transition between the two ordinary blow-up charts. The
strict equation transforms by the multiplicity, including when
the radius has become nilpotent. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
open EPIPaperI.ActualInitialWeightIdeals
universe u v w
variable {K : Type u} [Field K] {A : Type v} [CommRing A] {B : Type w} [CommRing B]

open PlaneBlowup
structure ChartOverlap (φ ψ : Bin A →+* B) : Prop where
  same : ∀ x, φ (C x) = ψ (C x)
  radius : φ (X 0) = ψ (X 0) * ψ (X 1)
  inverse : φ (X 1) * ψ (X 1) = 1

namespace ChartOverlap
variable {φ ψ : Bin A →+* B}

theorem same_moving (h : ChartOverlap φ ψ) (z : A × A) (g : Bin A) :
    φ (moving z 0 g) = ψ (moving z 1 g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [moving_C,moving_C,h.same]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    simp only [map_mul,hf,moving_X,map_add,h.same,h.radius]
    fin_cases i
    · simp [PlaneBlowup.ray]
    · simp [PlaneBlowup.ray,mul_assoc,mul_comm (ψ (X 1)),h.inverse]

theorem cut_transition (h : ChartOverlap φ ψ) {m : ℕ} (g : Bin A)
    (low : ∀ e : Fin 2 →₀ ℕ, e.degree < m → g.coeff e = 0) :
    φ (PlaneBlowup.cut 0 m g) * ψ (X 1)^m = ψ (PlaneBlowup.cut 1 m g) := by
  rw [PlaneBlowup.cut,PlaneBlowup.cut,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  have hm := le_of_not_gt (fun t => mem_support_iff.mp he (low e t))
  have hp : φ (X 1) ^ e 1 * ψ (X 1) ^ (e.degree - m) * ψ (X 1)^m = ψ (X 1)^e 0 := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hm,degree_eq,add_comm (e 0),pow_add,
      ← mul_assoc,← mul_pow,h.inverse,one_pow,one_mul]
  simp only [map_pow,map_mul,h.same,h.radius,mul_pow,
    show Fin.rev (0 : Fin 2) = 1 by decide,show Fin.rev (1 : Fin 2) = 0 by decide]
  rw [← hp]
  ring

theorem strict_transition {φ ψ : Bin K →+* B} (h : ChartOverlap φ ψ) {m : ℕ}
    {z : K × K} {g : Bin K} (e : g ∈ markedIdeal z ^ m) :
    φ (strict z 0 m g) * ψ (X 1)^m = ψ (strict z 1 m g) := by
  refine h.cut_transition (atPoint (markCoordinate z) g) ?_
  rw [atPoint_eq]
  exact low e

theorem same_blow {φ ψ : Bin K →+* B} (h : ChartOverlap φ ψ) (z : K × K) (g : Bin K) :
    φ (blow z 0 g) = ψ (blow z 1 g) := by
  have t := h.same_moving z g
  rw [moving,moving,RingHom.comp_apply,RingHom.comp_apply,atPoint_eq] at t
  exact t

end ChartOverlap
end
end EPI.Incidence.Coble.TwoWeights
