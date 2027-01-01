import EPIPaperISexticOriginalCobleDVRShiftedRadialActualGammaBranchCover
import EPIPaperISexticOriginalCobleActualGammaABranchCofinalRationalRead
import EPIPaperISexticOriginalCobleActualEulerSameArcRationalCech
import EPIPaperISexticOriginalCobleActualGammaAConductorSupport

/-! A physical cover of the entire original normalization chart Γ_A, and the
exact rational correction realized around every one of its twenty branches
inside the same moving family and using one actual marked DVR arc. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev A := CommRingCat.of (SrcA K)
private abbrev X := Spec (A K)
private abbrev G (v : Fin 10 → K × K) :=
  (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) ≫
    originalCobleDVROldToFirst K v

abbrev originalCobleDVRActualGammaAShiftedOpen (v : Fin 10 → K × K) (i : Fin 10) (c : K) :
    (X K).Opens :=
  G K v ⁻¹ᵁ (originalCobleDVRShiftedRadialOpen K v i c).val

private abbrev P := actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)
private abbrev U₀ : (X K).Opens := PrimeSpectrum.basicOpen (P K)
private abbrev V (v : Fin 10 → K × K) (j : Fin 10 × Bool) :=
  originalCobleDVRActualGammaAShiftedOpen K v j.1 (bif j.2 then 1 else 0)

theorem originalCobleDVRActualGammaA_shifted_cover (v : Fin 10 → K × K) :
    U₀ K ⊔ iSup (V K v) = ⊤ := by
  apply top_unique
  intro x hx
  by_cases h : x ∈ U₀ K
  · exact Or.inl h
  · have hn : P K ∈ x.asIdeal := not_not.mp (fun hz => h ((PrimeSpectrum.mem_basicOpen (P K) x).mpr hz))
    obtain ⟨⟨b,j⟩,rfl⟩ := (originalCobleActualGammaA_conductor_support_exact K x).mp hn
    let i := originalCobleFinTenOrder.symm j
    have hi : originalCobleFinTenOrder i = j := Equiv.apply_symm_apply _ _
    obtain ⟨c,hc,hq⟩ := originalCobleDVRShiftedGammaNamedBranch_some_actual_radial_open K v i b
    let q := originalCobleActualABranchPrime K (b,originalCobleFinTenOrder i)
    have hq' : q ∈ originalCobleDVRActualGammaAShiftedOpen K v i c :=
      (Scheme.Hom.mem_preimage (G K v)).mpr hq
    have he : q = originalCobleActualABranchPrime K (b,j) :=
      congrArg (fun u => originalCobleActualABranchPrime K (b,u)) hi
    refine Or.inr ((congrArg (fun u => u ∈ iSup (V K v)) he).mp ?_)
    rcases hc with rfl | rfl
    · exact (le_iSup (V K v) (i,false)) hq'
    · exact (le_iSup (V K v) (i,true)) hq'

theorem originalCobleDVRActualGammaA_same_arc_correction_in_shifted_chart :
    ∃ v : Fin 10 → K × K, ∀ (i : Fin 10) (b : Bool),
      let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
      ∃ (c : K) (d : SrcA K) (hd : d ≠ 0),
        (c=0 ∨ c=1) ∧ originalCobleActualABranchPrime K j ∈ PrimeSpectrum.basicOpen d ∧
        (PrimeSpectrum.basicOpen d : (X K).Opens) ≤ originalCobleDVRActualGammaAShiftedOpen K v i c ∧
        let D : (X K).Opens := PrimeSpectrum.basicOpen d
        ∃ s : Γ(Scheme.Opens.toScheme D,⊤),
          (Scheme.ΓSpecIso (CommRingCat.of (RatFunc K))).hom
            ((originalCobleActualGammaA_principal_generic K d hd).appTop s) =
              originalCobleDVRActualNormalizedDirectionalRational K v i -
                originalCobleActualEulerThreePoleRational K := by
  obtain ⟨v,hv⟩ := originalCobleDVRActual_sameArc_threePole_germs K
  refine ⟨v,fun i b => ?_⟩
  obtain ⟨c,hc,hp⟩ := originalCobleDVRShiftedGammaNamedBranch_some_actual_radial_open K v i b
  let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let W := originalCobleDVRActualGammaAShiftedOpen K v i c
  have hW : originalCobleActualABranchPrime K j ∈ W := (Scheme.Hom.mem_preimage (G K v)).mpr hp
  obtain ⟨r,hr⟩ := hv i b
  obtain ⟨d,hd,hdp,hdW,s,hs⟩ := originalCobleActualGammaA_branch_has_cofinal_rational_section K j W hW r
  exact ⟨c,d,hd,hc,hdp,hdW,s,hs.trans hr⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
