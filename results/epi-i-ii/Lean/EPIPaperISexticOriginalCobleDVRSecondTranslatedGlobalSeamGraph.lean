import EPISharedSpecMap
import EPIPaperISexticOriginalCobleDVRSecondTranslatedActualEulerProduct
import EPIPaperISexticOriginalCobleDVRSecondActualEulerQuadraticSeam
import EPIPaperICobleStandardBinaryTranslatedBaseReflection

/-! The true translated central seam is the original quadratic map
precomposed with the literal base reflection. Comparison on the
nonempty dominant finite chart is comparison of scheme morphisms. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
private abbrev zSquare : K[X] →+* SrcZ K :=
  Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K+1)^2)
private abbrev aSquare : K[X] →+* SrcA K :=
  Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K+1)^2)

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_zSquare_compatible : (zToA K).comp (zSquare K)=aSquare K := by
  apply Polynomial.ringHom_ext
  · intro c
    change zToA K (zSquare K (Polynomial.C c))=aSquare K (Polynomial.C c)
    exact (congrArg (zToA K) (Polynomial.eval₂_C _ _)).trans
      (((zToAAlg K).commutes c).trans (Polynomial.eval₂_C _ _).symm)
  · change zToA K (zSquare K Polynomial.X)=aSquare K Polynomial.X
    have h : zToA K (zCoord K+1)=aChartT K+1 := by
      change zToA K (zCoord K+1)=zToA K (zCoord K)+1
      exact (map_add (zToA K) _ _).trans (congrArg (fun z => zToA K (zCoord K)+z) (map_one _))
    exact (congrArg (zToA K) (Polynomial.eval₂_X _ _)).trans
      ((map_pow (zToA K) _ 2).trans ((congrArg (fun z => z^2) h).trans (Polynomial.eval₂_X _ _).symm))

theorem originalCobleGammaTranslatedSeamSquare_on_full_Z_of_A
    (F : standardBinaryProj K ⟶ standardBinaryProj K)
    (hA : originalGammaAtoBinary K≫F=M (aSquare K)≫standardBinaryPolynomialChartArrow K 0) :
    standardBinaryChartArrow K 1≫F=M (zSquare K)≫standardBinaryPolynomialChartArrow K 0 := by
  let _ : IsDomain (SrcZ K) := Function.Injective.isDomain
    (zIso K).symm.toRingHom (zIso K).symm.injective
  let _ : IsDominant (M (zToA K)) := originalCobleGammaA_to_Z_dominant K
  have hZ : originalGammaAtoBinary K=M (zToA K)≫standardBinaryChartArrow K 1 :=
    original_Coble_Gamma_A_to_binary_via_actual_zToA K
  apply ext_of_isDominant (M (zToA K))
  calc
    _ = (M (zToA K)≫standardBinaryChartArrow K 1)≫F := (Category.assoc _ _ _).symm
    _ = originalGammaAtoBinary K≫F := congrArg (·≫F) hZ.symm
    _ = M (aSquare K)≫standardBinaryPolynomialChartArrow K 0 := hA
    _ = M ((zToA K).comp (zSquare K))≫standardBinaryPolynomialChartArrow K 0 :=
      congrArg (fun k => M k≫standardBinaryPolynomialChartArrow K 0) (actual_zSquare_compatible K).symm
    _ = (M (zToA K)≫M (zSquare K))≫standardBinaryPolynomialChartArrow K 0 :=
      congrArg (·≫standardBinaryPolynomialChartArrow K 0) (EPI.Shared.specMap_comp (zSquare K) (zToA K)).symm
    _ = _ := Category.assoc _ _ _


def standardBinaryTranslatedSquarePolynomial : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom Polynomial.C ((Polynomial.X+1)^2)

private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev pz := originalCobleDVRActualTranslatedEulerProjection K A Q hm

def originalCobleDVRSecondTranslatedActualEulerSeamQuadraticMap : standardBinaryProj K ⟶ standardBinaryProj K :=
  (e K).inv≫s K≫pz K A Q hm
private abbrev f := originalCobleDVRSecondTranslatedActualEulerSeamQuadraticMap K A Q hm

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_translated_Z_square_dehom :
    (standardBinaryDehom K 1).comp
      (Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K+1)^2)) =
      standardBinaryTranslatedSquarePolynomial K := by
  apply Polynomial.ringHom_ext
  · intro c
    change standardBinaryDehom K 1
      (Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K+1)^2) (Polynomial.C c)) =
        standardBinaryTranslatedSquarePolynomial K (Polynomial.C c)
    exact (congrArg (standardBinaryDehom K 1) (Polynomial.eval₂_C _ _)).trans
      ((standardBinaryDehom_coeff K 1 c).trans (Polynomial.eval₂_C _ _).symm)
  · change standardBinaryDehom K 1
      (Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K+1)^2) Polynomial.X) =
        standardBinaryTranslatedSquarePolynomial K Polynomial.X
    exact (congrArg (standardBinaryDehom K 1) (Polynomial.eval₂_X _ _)).trans
      ((map_pow (standardBinaryDehom K 1) (zCoord K+1) 2).trans
        ((congrArg (·^2) ((map_add (standardBinaryDehom K 1) _ _).trans
          (congrArg₂ (·+·) (standardBinaryDehom_rev K 1) (map_one _)))).trans (Polynomial.eval₂_X _ _).symm))

theorem originalCobleDVRSecondTranslatedActualEulerSeamQuadraticMap_Z :
    standardBinaryPolynomialChartArrow K 1≫f K A Q hm =
      M (standardBinaryTranslatedSquarePolynomial K)≫standardBinaryPolynomialChartArrow K 0 := by
  have hA : originalGammaAtoBinary K≫f K A Q hm =
      M (Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K+1)^2))≫
        standardBinaryPolynomialChartArrow K 0 := by
    change (originalCobleGammaConormalAChart K≫(e K).hom)≫(e K).inv≫s K≫pz K A Q hm=_
    rw [Category.assoc,(e K).hom_inv_id_assoc]
    exact originalCobleDVRSecondTranslatedActualEulerProjection_GammaA_seam_square K A Q hm
  have hz := originalCobleGammaTranslatedSeamSquare_on_full_Z_of_A K (f K A Q hm) hA
  let d := standardBinaryDehom K 1
  let b := Polynomial.eval₂RingHom (algebraMap K (SrcZ K)) ((zCoord K+1)^2)
  change (M d≫standardBinaryChartArrow K 1)≫f K A Q hm=_
  calc
    _ = M d≫standardBinaryChartArrow K 1≫f K A Q hm := Category.assoc _ _ _
    _ = M d≫M b≫standardBinaryPolynomialChartArrow K 0 := congrArg (M d≫·) hz
    _ = M (d.comp b)≫standardBinaryPolynomialChartArrow K 0 :=
      (Category.assoc _ _ _).symm.trans (congrArg (·≫standardBinaryPolynomialChartArrow K 0) (EPI.Shared.specMap_comp b d))
    _ = _ := congrArg (fun z => M z≫standardBinaryPolynomialChartArrow K 0) (actual_translated_Z_square_dehom K)



omit [CharZero K] [IsAlgClosed K] in
private theorem reflection_square_polynomial :
    (standardBinaryTranslatedBaseReflectionPolynomial K).comp (standardBinarySquarePolynomial K)=
      standardBinaryTranslatedSquarePolynomial K := by
  apply Polynomial.ringHom_ext
  · intro c
    change standardBinaryTranslatedBaseReflectionPolynomial K (standardBinarySquarePolynomial K (Polynomial.C c))=_
    exact (congrArg (standardBinaryTranslatedBaseReflectionPolynomial K) (Polynomial.eval₂_C _ _)).trans
      ((Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_C _ _).symm)
  · change standardBinaryTranslatedBaseReflectionPolynomial K (standardBinarySquarePolynomial K Polynomial.X)=_
    rw [show standardBinarySquarePolynomial K Polynomial.X=(Polynomial.X : K[X])^2 from Polynomial.eval₂_X _ _,map_pow]
    rw [show standardBinaryTranslatedBaseReflectionPolynomial K Polynomial.X=(-Polynomial.X-1 : K[X]) from Polynomial.eval₂_X _ _]
    exact (by ring : (-Polynomial.X-1 : K[X])^2=(Polynomial.X+1)^2).trans (Polynomial.eval₂_X _ _).symm

theorem originalCobleDVRSecondTranslatedActualEulerSeamQuadraticMap_eq_reflection :
    f K A Q hm=(standardBinaryTranslatedBaseReflection K).hom≫originalCobleDVRSecondActualEulerSeamQuadraticMap K := by
  let j := standardBinaryPolynomialChartArrow K 1
  let _ : IsIntegral (standardBinaryProj K) := standardBinaryProj_isIntegral K
  let _ : IsOpenImmersion j := inferInstance
  let _ : Nonempty (Spec (CommRingCat.of K[X])) := inferInstance
  let _ : IsDominant j := (isDominant_iff j).mpr ((IsOpenImmersion.isOpen_range j).dense (Set.range_nonempty j))
  apply ext_of_isDominant j
  calc
    _ = M (standardBinaryTranslatedSquarePolynomial K)≫standardBinaryPolynomialChartArrow K 0 :=
      originalCobleDVRSecondTranslatedActualEulerSeamQuadraticMap_Z K A Q hm
    _ = M ((standardBinaryTranslatedBaseReflectionPolynomial K).comp (standardBinarySquarePolynomial K))≫
        standardBinaryPolynomialChartArrow K 0 := congrArg (fun z => M z≫standardBinaryPolynomialChartArrow K 0)
          (reflection_square_polynomial K).symm
    _ = M (standardBinaryTranslatedBaseReflectionPolynomial K)≫M (standardBinarySquarePolynomial K)≫
        standardBinaryPolynomialChartArrow K 0 :=
      (congrArg (·≫standardBinaryPolynomialChartArrow K 0)
        (EPI.Shared.specMap_comp (standardBinarySquarePolynomial K) (standardBinaryTranslatedBaseReflectionPolynomial K)).symm).trans
        (Category.assoc _ _ _)
    _ = M (standardBinaryTranslatedBaseReflectionPolynomial K)≫j≫originalCobleDVRSecondActualEulerSeamQuadraticMap K :=
      congrArg (M (standardBinaryTranslatedBaseReflectionPolynomial K)≫·)
        (originalCobleDVRSecondActualEulerSeamQuadraticMap_Z K).symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      ((congrArg (·≫originalCobleDVRSecondActualEulerSeamQuadraticMap K)
        (standardBinaryTranslatedBaseReflection_polynomial_chart K).symm).trans (Category.assoc _ _ _))

end EPIPaperISexticProj.E0AlgebraicSpecialization
