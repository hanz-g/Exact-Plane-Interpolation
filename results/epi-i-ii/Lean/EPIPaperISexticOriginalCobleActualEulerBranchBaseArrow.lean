import EPIPaperISexticOriginalCobleActualEulerBranchLocalization
import EPIPaperICobleStandardBinaryPolynomialProduct
import EPIPaperISexticOriginalCobleGammaConormalAChartRange

/-! The branch denominator map is geometric: its original SrcA base arrow
over the actual normalization equals the finite y-coordinate arrow.
This uses the literal Proj localization and the original Γ≃binary Proj. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev p (i : ActualE0BranchIndex) : K[X] →+* L K i := (ι K i).comp Polynomial.C
private abbrev b := originalCobleGammaConormalAChart K
private abbrev e := originalCobleStrictTransformIsoSource K

omit [CharZero K] [IsAlgClosed K] in
private theorem actualFiniteChart_dehom :
    (zEval K).toRingHom = standardBinaryDehom K (1 : Fin 2) := by
  apply RingHom.ext
  intro x
  obtain ⟨f,rfl⟩ := zPoly_surjective K x
  have h : (standardBinaryDehom K (1 : Fin 2)).comp (zPoly K).toRingHom =
      RingHom.id (K[X]) := by
    apply Polynomial.ringHom_ext
    · intro c
      change standardBinaryDehom K 1 (zPoly K (Polynomial.C c))=Polynomial.C c
      exact (congrArg (standardBinaryDehom K 1) (Polynomial.aeval_C (zCoord K) c)).trans
        (standardBinaryDehom_coeff K 1 c)
    · change standardBinaryDehom K 1 (zPoly K Polynomial.X)=Polynomial.X
      exact (congrArg (standardBinaryDehom K 1) (Polynomial.aeval_X (zCoord K))).trans
        (standardBinaryDehom_rev K 1)
  exact (DFunLike.congr_fun (zEval_zPoly K) f).trans (RingHom.congr_fun h f).symm

private theorem actualBranchBaseMap_zToA (i : ActualE0BranchIndex) :
    (originalCobleActualEulerBranchBaseMap K i).comp (zToA K) =
      (p K i).comp (standardBinaryDehom K (1 : Fin 2)) := by
  apply RingHom.ext
  intro x
  obtain ⟨f,rfl⟩ := zPoly_surjective K x
  change originalCobleActualEulerBranchBaseMap K i (actualAChartXZPolynomial K f) =
    p K i (standardBinaryDehom K 1 (zPoly K f))
  exact (originalCobleActualEulerBranchBaseMap_polynomial K i f).trans
    (congrArg (p K i) ((DFunLike.congr_fun (zEval_zPoly K) f).symm.trans
      (RingHom.congr_fun (actualFiniteChart_dehom K) (zPoly K f))))

theorem originalCobleActualEulerBranchBaseArrow_over_binary (i : ActualE0BranchIndex) :
    Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchBaseMap K i))≫b K≫(e K).hom =
      Spec.map (CommRingCat.ofHom (p K i))≫standardBinaryPolynomialChartArrow K (1 : Fin 2) := by
  let f := CommRingCat.ofHom (originalCobleActualEulerBranchBaseMap K i)
  let h := CommRingCat.ofHom (zToA K)
  let g := CommRingCat.ofHom (standardBinaryDehom K (1 : Fin 2))
  let k := CommRingCat.ofHom (p K i)
  let c := standardBinaryChartArrow K (1 : Fin 2)
  have hA : Spec.map h≫c=literalSourceChartInclusion K 0 := by
    change Spec.map (CommRingCat.ofHom (awayMap (grade K) (zOther_grade K) (A_factored K)))≫
      Proj.awayι (grade K) (coordZ K) (coordZ_grade K) (by decide : 0<1)=_
    exact Proj.SpecMap_awayMap_awayι (𝒜 := grade K) (coordZ_grade K) (by decide : 0<1)
      (zOther_grade K) (A_factored K)
  have hb : b K≫(e K).hom=literalSourceChartInclusion K 0 := by
    change (literalSourceChartInclusion K 0≫(e K).inv)≫(e K).hom=_
    rw [Category.assoc,(e K).inv_hom_id,Category.comp_id]
  have hR : h≫f=g≫k := by
    apply CommRingCat.hom_ext
    exact actualBranchBaseMap_zToA K i
  calc
    _ = Spec.map f≫literalSourceChartInclusion K 0 := congrArg (Spec.map f≫·) hb
    _ = Spec.map f≫Spec.map h≫c := congrArg (Spec.map f≫·) hA.symm
    _ = Spec.map (h≫f)≫c := (Category.assoc _ _ _).symm.trans
      (congrArg (·≫c) (Spec.map_comp h f).symm)
    _ = Spec.map (g≫k)≫c := congrArg (fun w => Spec.map w≫c) hR
    _ = _ := (congrArg (·≫c) (Spec.map_comp g k)).trans (Category.assoc _ _ _)

end EPIPaperISexticProj.E0AlgebraicSpecialization
