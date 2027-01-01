import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamLaurentPolynomials
import EPIPaperISexticOriginalCobleDVRSecondActualEulerFiniteSeamIdeal
import EPIPaperISexticOriginalCobleDVRSecondActualEulerReciprocalSeamCell
import EPIPaperISexticOriginalCobleDVRSecondActualEulerMixedSeamCells
import EPIActualAffineOpenSpecRingSpan

/-! Four signed physical generators of the genuine closed Γ-seam
ideal on the full original Euler polynomial cells. The signs give
a single homogeneous graph relation, enabling the genuine line cocycle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev D := (s K).ker
private abbrev c (i j : Fin 2) := originalCobleDVRSecondActualEulerPolynomialCell K i j
private abbrev R := CommRingCat.of ((K[X])[X])

private theorem seam_kernel_of_cartesian {P : CommRingCat.{u}}
    (a : Spec P ⟶ Spec (R K)) (b : Spec P ⟶ OriginalCobleActualStrictTransform K)
    (i j : Fin 2) (h : IsPullback a b (c K i j) (s K))
    (E : R K ⟶ P) (ha : a=Spec.map E)
    (g : R K) (hE : RingHom.ker E.hom=Ideal.span (Set.singleton g)) :
    (D K).comap (c K i j)=ofIdealTop ((Ideal.span (Set.singleton g)).map (Scheme.ΓSpecIso (R K)).inv.hom) := by
  let _ : IsClosedImmersion (s K) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (originalCobleDVRSecondCentralGammaSeam_cartesian K (v K))
      (originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K (v K))
  let _ : QuasiCompact (s K) := inferInstance
  have hK : a.ker=(D K).comap (c K i j) := by
    ext V : 2
    rw [ideal_comap_of_isOpenImmersion,
      Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (s K) a b (c K i j) h]
  let liftIdeal (L : Ideal (R K)) : (Spec (R K)).IdealSheafData :=
    ofIdealTop (L.map (Scheme.ΓSpecIso (R K)).inv.hom)
  have hMap : liftIdeal (RingHom.ker E.hom) = liftIdeal (Ideal.span (Set.singleton g)) :=
    congrArg liftIdeal hE
  have hSpec : (Spec.map E).ker = liftIdeal (RingHom.ker E.hom) :=
    Scheme.Hom.ker_Spec_map E
  have hArrow : a.ker = (Spec.map E).ker :=
    congrArg (fun f : Spec P ⟶ Spec (R K) => f.ker) ha
  exact hK.symm.trans (hArrow.trans (hSpec.trans hMap))

private theorem finite_cell_principal :
    (D K).comap (c K 1 0)=ofIdealTop
      ((Ideal.span (Set.singleton (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)))).map
        (Scheme.ΓSpecIso (R K)).inv.hom) :=
  (originalCobleDVRSecondActualEulerFiniteSeamIdeal_principal K).trans
    (congrArg ofIdealTop
      (((Ideal.map_span (Scheme.ΓSpecIso (R K)).inv.hom _).trans
        (congrArg Ideal.span Set.image_singleton)).symm))

private theorem reciprocal_cell_principal :
    (D K).comap (c K 0 1)=ofIdealTop
      ((Ideal.span (Set.singleton (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)))).map
        (Scheme.ΓSpecIso (R K)).inv.hom) :=
  seam_kernel_of_cartesian K (originalCobleDVRSecondActualEulerReciprocalSeamCellArrow K)
    (originalCobleDVRSecondActualEulerReciprocalSeamGammaChart K) 0 1
    (originalCobleDVRSecondActualEulerReciprocalSeamCell_cartesian K)
    (CommRingCat.ofHom (eulerSquareGraphEval K)) rfl _
    (eulerSquareGraphEval_kernel K)

private theorem mixed_cell_principal (i : Fin 2) :
    (D K).comap (c K i i)=ofIdealTop
      ((Ideal.span (Set.singleton (eulerMixedSquareGraphEquation K))).map
        (Scheme.ΓSpecIso (R K)).inv.hom) :=
  seam_kernel_of_cartesian K (originalCobleDVRSecondActualEulerMixedSeamCellArrow K)
    (originalCobleDVRSecondActualEulerMixedSeamGammaChart K i) i i
    (originalCobleDVRSecondActualEulerMixedSeamCell_cartesian K i)
    (CommRingCat.ofHom (eulerMixedSquareGraphEval K)) rfl _
    (eulerMixedSquareGraphEval_kernel K)

theorem originalCobleDVRSecondActualEulerSeamPolynomial_comap (i j : Fin 2) :
    (D K).comap (c K i j)=ofIdealTop
      ((Ideal.span (Set.singleton (originalCobleDVRSecondActualEulerSeamPolynomial K i j))).map
        (Scheme.ΓSpecIso (R K)).inv.hom) := by
  fin_cases i <;> fin_cases j
  · exact mixed_cell_principal K 0
  · change (D K).comap (c K 0 1)=ofIdealTop
      ((Ideal.span (Set.singleton (-(Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))))).map
        (Scheme.ΓSpecIso (R K)).inv.hom)
    exact (reciprocal_cell_principal K).trans
      (congrArg (fun L : Ideal (R K) => ofIdealTop (L.map (Scheme.ΓSpecIso (R K)).inv.hom))
        (Ideal.span_singleton_neg (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))).symm)
  · exact finite_cell_principal K
  · change (D K).comap (c K 1 1)=ofIdealTop
      ((Ideal.span (Set.singleton (-(eulerMixedSquareGraphEquation K)))).map
        (Scheme.ΓSpecIso (R K)).inv.hom)
    exact (mixed_cell_principal K 1).trans
      (congrArg (fun L : Ideal (R K) => ofIdealTop (L.map (Scheme.ΓSpecIso (R K)).inv.hom))
        (Ideal.span_singleton_neg (eulerMixedSquareGraphEquation K)).symm)

abbrev originalCobleDVRSecondActualEulerSeamAffine (i j : Fin 2) : (W K).affineOpens :=
  ⟨(c K i j).opensRange,isAffineOpen_opensRange (c K i j)⟩
abbrev originalCobleDVRSecondActualEulerSeamCellRead (i j : Fin 2) :
    Γ(W K,(originalCobleDVRSecondActualEulerSeamAffine K i j).val) ≃+* (K[X])[X] :=
  actualAffineOpenSpecRead (c K i j) _ rfl (c K i j).preimage_opensRange.ge
abbrev originalCobleDVRSecondActualEulerSeamGenerator (i j : Fin 2) :
    Γ(W K,(originalCobleDVRSecondActualEulerSeamAffine K i j).val) :=
  (originalCobleDVRSecondActualEulerSeamCellRead K i j).symm
    (originalCobleDVRSecondActualEulerSeamPolynomial K i j)

theorem originalCobleDVRSecondActualEulerSeamGenerator_principal (i j : Fin 2) :
    (D K).ideal (originalCobleDVRSecondActualEulerSeamAffine K i j)=
      Ideal.span (Set.singleton (originalCobleDVRSecondActualEulerSeamGenerator K i j)) :=
  actual_affine_open_ideal_span_from_native_Spec (c K i j)
    (originalCobleDVRSecondActualEulerSeamAffine K i j) rfl (c K i j).preimage_opensRange.ge
    (D K) (originalCobleDVRSecondActualEulerSeamPolynomial K i j)
    (originalCobleDVRSecondActualEulerSeamPolynomial_comap K i j)

theorem originalCobleDVRSecondActualEulerSeamGenerator_regular (i j : Fin 2) :
    IsRegular (originalCobleDVRSecondActualEulerSeamGenerator K i j) := by
  let e := originalCobleDVRSecondActualEulerSeamCellRead K i j
  let g := originalCobleDVRSecondActualEulerSeamGenerator K i j
  have hR := originalCobleDVRSecondActualEulerSeamPolynomial_regular K i j
  apply (Commute.isRegular_iff (fun b => mul_comm g b)).mpr
  intro a b h
  apply e.injective
  apply hR.left
  have hE : e g=originalCobleDVRSecondActualEulerSeamPolynomial K i j := e.apply_symm_apply _
  simpa only [map_mul,hE] using congrArg e h

end EPIPaperISexticProj.E0AlgebraicSpecialization
