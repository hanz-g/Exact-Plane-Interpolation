import BiranIIChartPower
import TauCeti.RingTheory.Ideal.AffineBlowup.Basic

/-! TauCeti's affine blow-up algebra itself, not a comparison hypothesis.
The base need not be normal. A nonzero denominator is only used to pass
from principal localization to the fraction field. -/
namespace BiranII
noncomputable section
variable {A : Type*} [CommRing A] (S L : Type*) [CommRing S] [Field L]
  [Algebra A S] [Algebra A L] [IsFractionRing A L] {I : Ideal A} {f : A}
  [IsLocalization.Away f S] (hf : f ≠ 0)

theorem tau_chart_eq (hi : f ∈ I) :
    I.affineBlowup f S = localizedChart S L hf I := by
  ext z
  exact (Ideal.mem_affineBlowup_iff hi).trans (localized_chart_mem S L hf I hi z).symm

def tauChartEquiv (hf : f ≠ 0) (hi : f ∈ I) :
    I.affineBlowup f S ≃ₐ[A] reesChart I f L :=
  (Subalgebra.equivOfEq _ _ (tau_chart_eq S L hf hi)).trans
    (localizedChartEquiv S L hf I hi)

include hf in
theorem tau_chart_test (hi : f ∈ I) (a : A) (n : ℕ) :
    let B := I.affineBlowup f S
    algebraMap A B a ∈ (I ^ n).map (algebraMap A B) ↔
    algebraMap A L a / algebraMap A L f ^ n ∈ reesChart I f L :=
  chart_power_test hf (tauChartEquiv S L hf hi) hi a n

end
end BiranII
