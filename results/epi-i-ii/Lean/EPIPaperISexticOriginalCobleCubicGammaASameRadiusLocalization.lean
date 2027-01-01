import EPIPaperISexticOriginalCobleOriginalGammaAOldReesOpenRatio

/-! On the same original normalized A coordinate ring, localize at the
product of the real old Rees overlap ratio and the real separator.
The old selected radius is then a unit times the genuine conductor
generator, and the original separator is invertible. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev F := originalCobleAffineNormalizationFromPlane K

theorem original_Coble_GammaA_same_selected_radius_localized
    (s t : actualReesIndex (J K)) (σ : Poly₂ K) (hn : F K s.val ≠ 0)
    (hp : (J K).map (F K) = Ideal.span (Set.singleton (F K s.val))) :
    let r := originalCobleActualGammaA_oldReesRatio K s t hn hp
    let A := Localization.Away (r * F K σ)
    let j : SrcA K →+* A := algebraMap (SrcA K) A
    IsUnit (j (F K σ)) ∧
      ∃ ρ : Aˣ, j (F K t.val) = (ρ : A) * j (F K s.val) := by
  let r := originalCobleActualGammaA_oldReesRatio K s t hn hp
  let A := Localization.Away (r * F K σ)
  let j : SrcA K →+* A := algebraMap (SrcA K) A
  have hu : IsUnit (j (r * F K σ)) :=
    IsLocalization.map_units A
      (⟨r * F K σ, ⟨1,pow_one _⟩⟩ : Submonoid.powers (r * F K σ))
  have hpair : IsUnit (j r) ∧ IsUnit (j (F K σ)) :=
    IsUnit.mul_iff.mp ((congrArg IsUnit (map_mul j r (F K σ))).mp hu)
  have hEq : j (F K s.val) * j r = j (F K t.val) :=
    (map_mul j _ _).symm.trans
      (congrArg j (originalCobleActualGammaA_oldReesRatio_mul K s t hn hp))
  refine ⟨hpair.2,hpair.1.unit,?_⟩
  exact (hEq.symm.trans (mul_comm _ _)).trans
    (congrArg (fun x : A => x * j (F K s.val)) hpair.1.unit_spec.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
