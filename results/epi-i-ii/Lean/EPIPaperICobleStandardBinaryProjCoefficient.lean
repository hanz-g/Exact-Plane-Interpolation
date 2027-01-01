import EPIPaperICobleStandardBinaryProjAtlas
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The binary polynomial Proj uses its canonical coefficient structural
map, with the actual coefficient arrow on both standard charts. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (D : Type u) [CommRing D]

/-- The structural arrow of the literal binary polynomial Proj. -/
abbrev standardBinaryProjection :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) D) ⟶ Spec (CommRingCat.of D) :=
  Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) D)

theorem standardBinaryChartArrow_over (i : Fin 2) :
    standardBinaryChartArrow D i ≫ standardBinaryProjection D =
      Spec.map (CommRingCat.ofHom
        (algebraMap D (Away (MvPolynomial.homogeneousSubmodule (Fin 2) D)
          (MvPolynomial.X i : MvPolynomial (Fin 2) D)))) :=
  Proj.awayι_toSpecCoeff _ (standardBinaryVar_mem D i) (by decide)

end EPIPaperI.CobleSecondBlowupChart
