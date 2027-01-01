import EPIPaperISexticOriginalCobleAffineCenterMarkedCut

/-! A point of the actual glued old arm outside its original puncture
comes from the real left Rees arm over one of the same marked affine
ideals. Use the exact weighted-support readback, not a new roster. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open A743 TwoOpenBase TwoOpenRees TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev L := OriginalCobleOldLeftReesArm K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)

theorem originalCobleOld_offPuncture_left_over_mark (x : Y K) (hx : x ∉ originalCobleOldDensePuncture K) :
    ∃ (y : L K) (i : Fin 10), originalCobleOldLeftEmbedding K y = x ∧
      EPIOneMarkedRees.markedIdeal (originalCobleAffineOrderedMark K i) ≤
        (show PrimeSpectrum (Poly₂ K) from πL K y).asIdeal := by
  classical
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  let π := originalCobleGluedOldProjection K
  let f := parameterization K
  let _ : IsOpenImmersion f := originalX₀CoverParameterization_openImmersion (K := K)
  have hxBase : π x ∉ originalCobleMarkedPlaneComplement K := hx
  have hSupp : π x ∈ (originalCobleOldCenterIdeal K).support := by
    apply Classical.not_not.mp
    intro h
    apply hxBase
    exact (congrArg (fun O => π x ∈ O) (originalCobleOldCenter_complement_eq K)).mp h
  have hSet :
      ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) =
        {z | ∃ i : Fin 10, (1 : ℕ) ≠ 0 ∧
          z ∈ Set.range (originalPointX₀ (originalCobleOldRosterA K i) (originalCobleOldRosterB K i))} := by
    simpa only [pow_one,originalCobleOldCenterIdeal] using
      EPIPaperI.OriginalX0WeightedSupport.original_weightedIntersection_support_exact
        (originalCobleOldRosterA K) (originalCobleOldRosterB K) (fun _ : Fin 10 => (1 : ℕ))
  have hSuppSet : π x ∈ ((originalCobleOldCenterIdeal K).support : Set (originalPlane K)) := hSupp
  rw [hSet] at hSuppSet
  obtain ⟨i,_,w,hw⟩ := hSuppSet
  let a := originalCobleOldRosterA K i
  let b := originalCobleOldRosterB K i
  let m := affineSpecAt a b
  have hMarkedArrow : f (m w) = π x := by
    change originalPointX₀ a b w = π x
    exact hw
  have hPlaneRange : π x ∈ f.opensRange :=
    Scheme.Hom.mem_opensRange.mpr ⟨m w,hMarkedArrow⟩
  have hPlaneOpen : π x ∈ originalOpen K :=
    (congrArg (fun O : (originalPlane K).Opens => π x ∈ O)
      (originalX₀CoverParameterization_range (K := K))).mp hPlaneRange
  have hxL : x ∈ originalCobleOldLeftImage K :=
    (Scheme.Hom.mem_preimage π).mpr hPlaneOpen
  have hxR : x ∈ j.opensRange :=
    (congrArg (fun O : (Y K).Opens => x ∈ O) (originalCobleOldLeftEmbedding_range K)).mpr hxL
  obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp hxR
  have hSquare : πL K ≫ f = j ≫ π :=
    (originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl).w
  have hRead : f (πL K y) = f (m w) := by
    calc
      _ = (πL K ≫ f) y := (Scheme.Hom.comp_apply (πL K) f y).symm
      _ = (j ≫ π) y := congrArg (fun k : L K ⟶ originalPlane K => k y) hSquare
      _ = π x := (Scheme.Hom.comp_apply j π y).trans (congrArg π hy)
      _ = _ := hMarkedArrow.symm
  have hAff : πL K y = m w := f.isOpenEmbedding.injective hRead
  refine ⟨y,i,hy,?_⟩
  intro r hr
  rw [hAff]
  change r ∈ (show PrimeSpectrum (Poly₂ K) from m w).asIdeal
  have hEval : (pointEval a b).toRingHom r = 0 := by
    apply RingHom.mem_ker.mp
    rw [originalPointEval_ker_eq_markedIdeal]
    exact hr
  let e : Poly₂ K →+* K := (pointEval a b).toRingHom
  let η : PrimeSpectrum K := w
  change r ∈ (PrimeSpectrum.comap e η).asIdeal
  change e r ∈ η.asIdeal
  exact hEval.symm ▸ Ideal.zero_mem η.asIdeal

end EPIPaperISexticProj.E0AlgebraicSpecialization
