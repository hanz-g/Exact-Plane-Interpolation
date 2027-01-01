import EPIPaperISexticOriginalCobleDVRShiftedRadialCoordinates
import EPIPaperISexticOriginalOldReesRatioPreimage

/-! The exact relative shifted radius chart specializes to the corresponding
degree-one native chart in the actual old blow-up. The nonzero value of
the old polynomial ensures this is an actual native chart index. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev q := originalCobleDVRShiftedRadialChartIndex K v
private abbrev U := originalCobleDVRShiftedRadialOpen K v

def originalCobleDVRShiftedRadialOldChartIndex
    (i : Fin 10) (c : K) (hn : ρ K (q K v i c).val ≠ 0) : actualReesIndex (J₀ K) :=
  ⟨ρ K (q K v i c).val,
    (congrArg (fun I : Ideal (Poly₂ K) => ρ K (q K v i c).val ∈ I)
      (show (J K v).map (ρ K) = J₀ K from
        by simpa only [pow_one] using originalCobleDVRMarkedCenter_pow_specializes K v 1)).mp
      (Ideal.mem_map_of_mem (ρ K) (q K v i c).property.1),
    hn⟩

theorem originalCobleDVRShiftedRadialOldChart_preimage
    (i : Fin 10) (c : K) (hn : ρ K (q K v i c).val ≠ 0) :
    originalCobleDVROldToFirst K v ⁻¹ᵁ (U K v i c).val =
      (originalCobleOldReesAffineToGlued K (originalCobleDVRShiftedRadialOldChartIndex K v i c hn)).opensRange := by
  let T := originalCobleDVRShiftedRadialIndex K v i c
  let s := separator (originalCobleDVRMarkedArc K v) i
  let n := originalCobleDVRSelectedReesDenominator K v T s
  let P := Proj.basicOpen (ReesG (J K v)) n
  let f := originalCobleDVRFirstLeft K v
  let f₀ := originalCobleOldLeftEmbedding K
  let Cut := originalCobleDVRMarkedProjCut K v
  let g := originalCobleDVROldToFirst K v
  let F := originalCobleDVRMarkedReesGradedCut K v
  let Q := originalCobleDVRShiftedRadialOldChartIndex K v i c hn
  let a₀ := originalCobleOldReesAffineToLeft K Q
  let n₀ := actualReesMonomial (J₀ K) Q
  let _ : IsOpenImmersion f := originalCobleDVRSelectedFirstLeft_openImmersion K v
  let _ : IsOpenImmersion f₀ := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion a₀ := by
    change IsOpenImmersion (Proj.awayι (ReesG (J₀ K)) n₀
      (reesAlgebra.monomialDegreeOne_mem_grade Q.property.1) Nat.zero_lt_one)
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  have hnRadial : n = actualReesMonomial (J K v) (q K v i c) :=
    original_coble_selected_denom_is_its_radius_index K v T s
      (original_coble_DVR_actual_separator_nonzero K v i)
  have hF : F (actualReesMonomial (J K v) (q K v i c)) = n₀ := by
    apply Subtype.ext
    change Polynomial.map (ρ K) (Polynomial.monomial 1 (q K v i c).val) =
      Polynomial.monomial 1 (ρ K (q K v i c).val)
    exact Polynomial.map_monomial (ρ K)
  have hFn : F n = n₀ := (congrArg (fun x => F x) hnRadial).trans hF
  have hP : Cut ⁻¹ᵁ P = Proj.basicOpen (ReesG (J₀ K)) (F n) := by
    unfold Cut originalCobleDVRMarkedProjCut
    exact Proj.map_preimage_basicOpen _ _ _
  have hPB : IsPullback Cut f₀ f g := originalCobleDVROldToFirst_left_chart K v
  have hIm : f₀ ''ᵁ (Cut ⁻¹ᵁ P) = g ⁻¹ᵁ (f ''ᵁ P) :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hPB P
  have ha : a₀.opensRange = Proj.basicOpen (ReesG (J₀ K)) n₀ :=
    Proj.opensRange_awayι (ReesG (J₀ K)) n₀
      (reesAlgebra.monomialDegreeOne_mem_grade Q.property.1) Nat.zero_lt_one
  change g ⁻¹ᵁ (f ''ᵁ P) = (a₀ ≫ f₀).opensRange
  calc
    _ = f₀ ''ᵁ (Cut ⁻¹ᵁ P) := hIm.symm
    _ = f₀ ''ᵁ a₀.opensRange := congrArg (fun V => f₀ ''ᵁ V)
      (hP.trans ((congrArg (Proj.basicOpen (ReesG (J₀ K))) hFn).trans ha.symm))
    _ = _ := (Scheme.Hom.opensRange_comp a₀ f₀).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
