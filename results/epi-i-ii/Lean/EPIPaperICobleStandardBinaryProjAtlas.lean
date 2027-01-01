import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Literal two-coordinate atlas and actual intersection of the binary polynomial Proj.
There is no dependency on the unmaterialized named Tau projectiveLine module. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
universe u

attribute [local instance] MvPolynomial.gradedAlgebra
variable (D : Type u) [CommRing D]

private abbrev binaryGrade :=
  MvPolynomial.homogeneousSubmodule (Fin 2) D

private abbrev binaryVar (i : Fin 2) : MvPolynomial (Fin 2) D := MvPolynomial.X i

theorem standardBinaryVar_mem (i : Fin 2) : binaryVar D i ∈ binaryGrade D 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X D i)

/-- The actual canonical open immersion of the i-th coordinate chart. -/
abbrev standardBinaryChartArrow (i : Fin 2) :
    Spec (CommRingCat.of (Away (binaryGrade D) (binaryVar D i))) ⟶
      Proj (binaryGrade D) :=
  Proj.awayι (binaryGrade D) (binaryVar D i) (standardBinaryVar_mem D i) (by decide)

/-- The canonical two-arm atlas, not merely an equality of its underlying sets. -/
def standardBinaryCover : (Proj (binaryGrade D)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (binaryGrade D) (binaryVar D)
    (m := fun _ => 1) (standardBinaryVar_mem D) (fun _ => by decide)
    (MvPolynomial.irrelevant_eq_span_X (Fin 2) D).le

theorem standardBinaryCover_cover (i : Fin 2) :
    (standardBinaryCover D).f i = standardBinaryChartArrow D i := rfl

/-- On a native chart the other standard open is the principal open of the
literal degree-zero ratio X_(i.rev)/X_i. -/
theorem standardBinaryChartArrow_preimage_rev (i : Fin 2) :
    standardBinaryChartArrow D i ⁻¹ᵁ Proj.basicOpen (binaryGrade D) (binaryVar D i.rev) =
      PrimeSpectrum.basicOpen (TauCeti.MvPolynomial.awayXRatio (R := D) i i.rev) := by
  have h := Proj.awayι_preimage_basicOpen (binaryGrade D) (standardBinaryVar_mem D i)
    (by decide : 0 < (1 : ℕ)) (standardBinaryVar_mem D i.rev) (by decide : 0 < (1 : ℕ))
  exact h.trans (congrArg (fun x : Away (binaryGrade D) (binaryVar D i) =>
    PrimeSpectrum.basicOpen x) (TauCeti.MvPolynomial.isLocalizationElem_X (R := D) i i.rev))

/-- Both projections of the same categorical pullback, on the literal product coordinate. -/
theorem standardBinaryOverlap_productCharts (i j : Fin 2) :
    ∃ k : pullback (standardBinaryChartArrow D i) (standardBinaryChartArrow D j) ≅
      Spec (CommRingCat.of (Away (binaryGrade D) (binaryVar D i * binaryVar D j))),
      k.inv ≫ pullback.fst (standardBinaryChartArrow D i) (standardBinaryChartArrow D j) =
        Spec.map (CommRingCat.ofHom (awayMap (binaryGrade D) (standardBinaryVar_mem D j)
          (rfl : binaryVar D i * binaryVar D j = binaryVar D i * binaryVar D j))) ∧
      k.inv ≫ pullback.snd (standardBinaryChartArrow D i) (standardBinaryChartArrow D j) =
        Spec.map (CommRingCat.ofHom (awayMap (binaryGrade D) (standardBinaryVar_mem D i)
          (mul_comm (binaryVar D i) (binaryVar D j)))) := by
  let k := Proj.pullbackAwayιIso (binaryGrade D) (standardBinaryVar_mem D i)
    (by decide : 0 < (1 : ℕ)) (standardBinaryVar_mem D j) (by decide : 0 < (1 : ℕ))
    (rfl : binaryVar D i * binaryVar D j = binaryVar D i * binaryVar D j)
  exact ⟨k, Proj.pullbackAwayιIso_inv_fst (binaryGrade D) (standardBinaryVar_mem D i)
    (by decide) (standardBinaryVar_mem D j) (by decide) rfl,
    Proj.pullbackAwayιIso_inv_snd (binaryGrade D) (standardBinaryVar_mem D i)
    (by decide) (standardBinaryVar_mem D j) (by decide) rfl⟩

end EPIPaperI.CobleSecondBlowupChart
