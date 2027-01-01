import EPIPaperISexticOriginalY0NamedChartScheme
import EPIPaperISexticActualE0AlgebraicSpecialization
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The exact ten affine image spectrum points transported through the original qY₀ chart.
Nonregularity is a consumer hypothesis here, not a new proof. -/
noncomputable section

open AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def originalY0SpecInclusion :
    Spec (CommRingCat.of (AffineImageRing K)) ⟶ LiteralSexticQuotientProj K :=
  (literalSexticQuotientY0ChartIso K).inv ≫ (literalSexticQuotientY0Open K).ι

instance : IsOpenImmersion (originalY0SpecInclusion K) := by
  unfold originalY0SpecInclusion
  infer_instance

variable [CharZero K] [IsAlgClosed K]

def originalY0MarkedPoint (i : ActualE0PairIndex) : LiteralSexticQuotientProj K :=
  originalY0SpecInclusion K (imagePoint K i : Spec (CommRingCat.of (AffineImageRing K)))

theorem originalY0MarkedPoint_injective : Function.Injective (originalY0MarkedPoint K) :=
  fun _ _ h => ten_distinct K ((originalY0SpecInclusion K).isOpenEmbedding.injective h)

def originalY0MarkedStalkEquiv (i : ActualE0PairIndex) :
    (LiteralSexticQuotientProj K).presheaf.stalk (originalY0MarkedPoint K i) ≃+*
      Localization.AtPrime (imagePoint K i).asIdeal := by
  let p : Spec (CommRingCat.of (AffineImageRing K)) := imagePoint K i
  let e := (asIso ((originalY0SpecInclusion K).stalkMap p)).commRingCatIsoToRingEquiv
  let e' := (StructureSheaf.stalkIso (AffineImageRing K) (imagePoint K i)).toRingEquiv
  exact e.trans e'.symm

theorem originalY0MarkedPoint_nonregular_of_affine (i : ActualE0PairIndex)
    (h : ¬ IsRegularLocalRing (Localization.AtPrime (imagePoint K i).asIdeal)) :
    ¬ IsRegularLocalRing
      ((LiteralSexticQuotientProj K).presheaf.stalk (originalY0MarkedPoint K i)) := by
  intro h'
  let : IsRegularLocalRing
      ((LiteralSexticQuotientProj K).presheaf.stalk (originalY0MarkedPoint K i)) := h'
  exact h (IsRegularLocalRing.of_ringEquiv (originalY0MarkedStalkEquiv K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
