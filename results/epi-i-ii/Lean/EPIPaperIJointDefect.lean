import EPISharedCoupledDefect
import EPIPaperIObstructionImage

/-! An unconditional bound on the possible exceptions. The two
previous symbol spaces need not vanish. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
open LinearMap
variable {A B : Div}

theorem obstruction_shift (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (z : approxSpace D b w) (e : obstruction D b w x y q p a c z = 0) :
    obstruction D b w x y q p a c (shiftT D b w z) = 0 := by
  rw [obstruction_zero z hq hp ha hc] at e
  rw [obstruction_zero _ hq hp ha hc,read_shift]
  exact ⟨Ideal.mul_mem_left _ _ e.1,Ideal.mul_mem_left _ _ e.2⟩

theorem previous_pair (hx : fibre K x ≠ 0) (hy : fibre K y ≠ 0)
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c) (wf : q*a ≤ w) (ws : p*c ≤ w)
    (z : approxSpace D b w) (e : obstruction D b w x y q p a c (shiftT D b w z) = 0) :
    (obstruction D b w x y q p a c z).1 ∈ symbols D b x y q p a c (q*a-1) ∧
    (obstruction D b w x y q p a c z).2 ∈ symbols D b y x p q c a (p*c-1) := by
  rw [obstruction_zero _ hq hp ha hc,read_shift] at e
  obtain ⟨f,s⟩ := (parameter K).predecessors hx hy cop hq hp ha hc e.1 e.2
  exact ⟨Submodule.subset_span ⟨_,approximate_test z (by omega),f,rfl⟩,
    Submodule.subset_span ⟨_,approximate_test z (by omega),s,rfl⟩⟩

theorem excess (hx : fibre K x ≠ 0) (hy : fibre K y ≠ 0)
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c) (wf : q*a ≤ w) (ws : p*c ≤ w)
    (M : Submodule K (R K))
    (ok : ∀ z : approxSpace D b w, obstruction D b w x y q p a c z = 0 →
      approxRed D b w z ∈ M) :
    finrank K ((residues D b w).map M.mkQ) ≤
      finrank K (symbols D b x y q p a c (q*a-1)) +
      finrank K (symbols D b y x p q c a (p*c-1)) := by
  have := obstruction_fd D b x y wf ws
  rw [← red_range,← range_comp]
  apply EPIShared.coupled (obstruction D b w x y q p a c) (shiftT D b w) _ _ _
    (obstruction_shift hq hp ha hc) _ _ (previous_pair hx hy cop hq hp ha hc wf ws)
  · intro z h
    rw [comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ok z h
  · intro z
    rw [comp_apply,red_shift,map_zero]

end
end EPI.Incidence.Coble.TwoWeights
