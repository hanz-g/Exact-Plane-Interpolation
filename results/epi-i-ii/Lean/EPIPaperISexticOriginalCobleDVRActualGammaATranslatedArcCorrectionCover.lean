import EPIPaperISexticOriginalCobleActualTranslatedEulerArcGerms
import EPIPaperISexticOriginalCobleDVRActualGammaASameArcCorrectionCover

/-! Read the genuinely NEW chosen translated-velocity arc in the
same literal old Γ_A physical branch opens via the existing generic
cofinal refinement and same true field map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev A := CommRingCat.of (SrcA K)
private abbrev X := Spec (A K)
private abbrev G (v : Fin 10 → K × K) :=
  (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) ≫
    originalCobleDVROldToFirst K v
theorem originalCobleDVRActualGammaA_translated_arc_correction_in_shifted_chart (shift : K) :
    let v := originalCobleDVRActualTranslatedEulerCechArc K shift
    ∀ (i : Fin 10) (b : Bool),
      let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
      ∃ (c : K) (d : SrcA K) (hd : d ≠ 0),
        (c=0 ∨ c=1) ∧ originalCobleActualABranchPrime K j ∈ PrimeSpectrum.basicOpen d ∧
        (PrimeSpectrum.basicOpen d : (X K).Opens) ≤ originalCobleDVRActualGammaAShiftedOpen K v i c ∧
        let D : (X K).Opens := PrimeSpectrum.basicOpen d
        ∃ s : Γ(Scheme.Opens.toScheme D,⊤),
          (Scheme.ΓSpecIso (CommRingCat.of (RatFunc K))).hom
            ((originalCobleActualGammaA_principal_generic K d hd).appTop s) =
              originalCobleDVRActualNormalizedDirectionalRational K v i -
                originalCobleActualTranslatedEulerThreePoleRational K shift := by
  intro v i b
  obtain ⟨c,hc,hp⟩ := originalCobleDVRShiftedGammaNamedBranch_some_actual_radial_open K v i b
  let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let W := originalCobleDVRActualGammaAShiftedOpen K v i c
  have hW : originalCobleActualABranchPrime K j ∈ W := (Scheme.Hom.mem_preimage (G K v)).mpr hp
  obtain ⟨r,hr⟩ := originalCobleDVRActual_chosenTranslatedArc_threePole_germs K shift i b
  obtain ⟨d,hd,hdp,hdW,s,hs⟩ := originalCobleActualGammaA_branch_has_cofinal_rational_section K j W hW r
  exact ⟨c,d,hd,hc,hdp,hdW,s,hs.trans hr⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
