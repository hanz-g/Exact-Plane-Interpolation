import EPIPaperISexticOriginalCobleDVRPlaneOldCutDenominatorTransport
import EPIPaperISexticOriginalCobleDVRFirstAffineFixedSexticOldReduction
import EPIPaperISexticOriginalCobleOldPuncturedAffineSexticRead
import EPIPaperISexticOriginalCobleDVRSecondCenterFixedSexticPair
import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs

/-! At every point on a chosen actual punctured axis affine the
ordinary original relative plane sextic and τ give genuine native
second-Rees indices. This discharges the old section equation using
literal plane cut, literal old denominator and actual old Γ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev Y₀ := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev g := originalCobleActualStrictTransformInclusion K
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev π₀ := originalCobleGluedOldProjection K
private abbrev F := originalCobleDVRPlaneGradedCut K
private abbrev X (i : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
private abbrev D (i : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K) (X K i)
private abbrev D₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) ((F K) (X K i))
private abbrev W (U : (Y K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U

theorem originalCobleDVRSecond_actual_punctured_axis_fixedF_pair
    (i : Fin 3) (U : (Y K v).affineOpens) (x : OriginalCobleActualStrictTransform K)
    (hx : originalCobleDVRSecondCenterInclusion K v x ∈ U.val)
    (hU : U.val ≤ (π K v) ⁻¹ᵁ D K i)
    (hP : (W K v U).val ≤ originalCobleOldPuncturedOpen K) :
    let gF := originalCobleDVRFirstFixedSexticOnAffine K v i U (D K i) le_rfl hU
    ∃ r : OriginalCobleDVRSecondCentralPairIndex K v,
      ∃ h : r.U=U,
      cast (congrArg (fun V : (Y K v).affineOpens => (Γ(Y K v,V.val) : Type u)) h) r.tg.val = gF := by
  let W₀ := W K v U
  let r := originalCobleDVRSecondAffineReduction K v U
  let gF := originalCobleDVRFirstFixedSexticOnAffine K v i U (D K i) le_rfl hU
  let a := originalCobleDVRSecondAffineTau K v U
  let T := Γ(Y K v,U.val)
  let I := (originalCobleDVRSecondCenter K v).ideal U
  have hx₀ : g K x ∈ W₀.val := by
    change g K x ∈ (j K v) ⁻¹ᵁ U.val
    exact (Scheme.Hom.mem_preimage (j K v)).mpr
      ((congrArg (fun y : Y K v => y∈U.val) (Scheme.Hom.comp_apply (g K) (j K v) x)).mp hx)
  let hNon : Nonempty W₀.val := ⟨⟨g K x,hx₀⟩⟩
  let _ : Nonempty W₀.val := hNon
  let _ : Nontrivial Γ(Y₀ K,W₀.val) := Scheme.component_nontrivial (Y₀ K) W₀.val
  have hD : IsDomain T := originalCobleDVRFirst_nonempty_affine_sections_domain K v U _ hx
  let _ : IsDomain T := hD
  let hOld := originalCobleDVRFirstAffine_fixed_sextic_old_preimage K v i U hU
  have hd : (F K) (X K i) = planeY K i := originalCobleDVRPlaneGradedCut_coordinate K i
  have hB : W₀.val ≤ (π₀ K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K i) :=
    hOld.trans (congrArg (fun d => (π₀ K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) d) hd).le
  let s := Proj.awayToSection (originalCobleDVRPlaneGrading K) (X K i)
    (originalCobleDVRPlaneFixedSexticFraction K i)
  have hs : originalCobleDVRPlaneSexticOnActualSubopen K i (D K i) le_rfl = s := by
    change ((originalCobleDVRPlane K).presheaf.map (homOfLE (le_rfl : D K i ≤ D K i)).op) s = s
    simp only [homOfLE_refl,op_id]
    exact ConcreteCategory.congr_hom ((originalCobleDVRPlane K).presheaf.map_id (Opposite.op (D K i))) s
  have hf : gF = (π K v).appLE (D K i) U.val hU s :=
    congrArg ((π K v).appLE (D K i) U.val hU) hs
  have hRF : r gF = (π₀ K).appLE (Proj.basicOpen (planeGrade K) (planeY K i)) W₀.val hB
      (Proj.awayToSection (planeGrade K) (planeY K i) (originalCoblePlaneChartSextic K i)) :=
    (congrArg r hf).trans
      ((originalCobleDVRFirstAffine_fixed_sextic_actual_old_reduction K v i U hU hOld).trans
        (originalCobleDVRPlaneOldSexticAfterExactCut_pullback_identifies_original_F K i (π₀ K) W₀.val hOld hB))
  obtain ⟨hReg,hIdeal⟩ :=
    originalCobleOldStrictTransform_actual_punctured_affine_regular_plane_frame K i W₀ hNon hP hB
  have hReg' : IsRegular (r gF) := (congrArg IsRegular hRF).mpr hReg
  have hIdeal' : (originalCobleStrictTransformIdeal K).ideal W₀ = Ideal.span (Set.singleton (r gF)) :=
    hIdeal.trans (congrArg (fun y => Ideal.span (Set.singleton y)) hRF.symm)
  obtain ⟨hI,hA,hg,ha⟩ := originalCobleDVRSecondCenter_fixed_sextic_tau_native_pair K v i U
    (D K i) le_rfl hU hIdeal' hReg'
  have hAI : a∈I := (congrArg (fun L : Ideal T => a∈L) hI).mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have hGI : gF∈I := (congrArg (fun L : Ideal T => gF∈L) hI).mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hG₀ : gF ≠ 0 := fun h =>
    hReg'.ne_zero ((congrArg r h).trans (map_zero r))
  let t : actualReesIndex I := ⟨a,hAI,hA.ne_zero⟩
  let s : actualReesIndex I := ⟨gF,hGI,hG₀⟩
  let P : OriginalCobleDVRSecondCentralPairIndex K v := ⟨U,t,s,hD,rfl,hI,hg,ha⟩
  exact ⟨P,rfl,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
