import EPIPaperICobleStandardBinaryAffineNormalize

/-! The exact affine change of coframe (1,0) is the identity on the
same actual standard binary Proj. Thus the selected Γ_A Euler map is
the finite normalized axis map with coefficients a=1, c=0. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (D : Type u) [CommRing D]
private abbrev A := MvPolynomial (Fin 2) D
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 2) D

theorem standardBinaryAffineNormalizeIso_one_zero :
    (standardBinaryAffineNormalizeIso D (1 : Dˣ) 0).hom=𝟙 (Proj (G D)) := by
  let E := standardBinaryAffineNormalizeGraded D (1 : D) 0
  have e₀ : E.toRingHom=RingHom.id (A D) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      exact standardBinaryAffineNormalize_C D 1 0 d
    · intro i
      fin_cases i
      · exact standardBinaryAffineNormalize_X0 D 1 0
      · change E (MvPolynomial.X (1 : Fin 2))=MvPolynomial.X (1 : Fin 2)
        exact (standardBinaryAffineNormalize_X1 D 1 0).trans (by rw [map_one,map_zero,one_mul,zero_mul,sub_zero])
  have e : E=GradedRingHom.id (G D) := GradedRingHom.ext (RingHom.congr_fun e₀)
  change Proj.map E _=𝟙 (Proj (G D))
  exact (Proj.map_congr e _ _).trans Proj.map_id

end EPIPaperI.CobleSecondBlowupChart
