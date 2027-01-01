import EPIIIndependentLaurentSlotCoefficient
import Mathlib.RingTheory.MvPowerSeries.Basic

namespace EPI.Polar.IndependentSlots.Literal
open Matrix MvPolynomial
set_option autoImplicit false
noncomputable section
variable {K I J D : Type*} [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

/-- An independent tag coefficient in the actual ring of multivariate regular
series, then the exact simultaneous residue of all regular factors. -/
theorem literal_independent_formal_residue
    (A : Matrix I J (MvPowerSeries D K)) (B : Matrix J I (MvPowerSeries D K))
    (e : I → J) (he : Function.Injective e) :
    MvPowerSeries.constantCoeff
      ((slotMatrix A B).det.coeff ((allOnce I).mapDomain e)) =
        ((A.submatrix id e).map MvPowerSeries.constantCoeff).det *
        ((B.submatrix e id).map MvPowerSeries.constantCoeff).det := by
  rw [selected_slot_coefficient A B e he, map_mul]
  let c : MvPowerSeries D K →+* K := MvPowerSeries.constantCoeff
  let S : Matrix I I (MvPowerSeries D K) := A.submatrix id e
  let T : Matrix I I (MvPowerSeries D K) := B.submatrix e id
  have hS : c S.det = (S.map c).det := RingHom.map_det c S
  have hT : c T.det = (T.map c).det := RingHom.map_det c T
  change c S.det * c T.det = (S.map c).det * (T.map c).det
  exact congrArg₂ (· * ·) hS hT

/-- A nonzero monomial has precisely the exterior degree many slots and each tag is used at most once. -/
theorem literal_independent_polynomial_squarefree
    (A : Matrix I J (MvPolynomial D K)) (B : Matrix J I (MvPolynomial D K))
    (s : J →₀ ℕ) (hs : (slotMatrix A B).det.coeff s ≠ 0) :
    s.support.card = Fintype.card I ∧ ∀ j, s j ≤ 1 :=
  nonzero_coefficient_squarefree A B s hs

end
end EPI.Polar.IndependentSlots.Literal
