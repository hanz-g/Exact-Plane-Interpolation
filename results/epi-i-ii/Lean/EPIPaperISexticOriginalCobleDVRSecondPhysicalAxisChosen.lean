import EPIPaperISexticOriginalCobleDVRSecondActualAxisPairNeighbourhood

/-! A single witness for each genuine complementary axis neighborhood,
preserving the actual physical first-family pair, native normalizing unit,
actual three marked poles and ordered Rees charts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev V (b : Bool) := originalCobleDVRSecondPhysicalAxisBaseOpen K b
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev j (b : Bool) : Fin 3 := if b then 1 else 2
private abbrev B (b : Bool) := Proj.basicOpen (grade K) (MvPolynomial.X (k b))
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev L (b : Bool) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X (j b) : MvPolynomial (Fin 3) (PowerSeries K))
private theorem axis_le_X (b : Bool) : V K b ≤ B K b := inf_le_left
private theorem axis_le_form (b : Bool) : V K b ≤ Proj.basicOpen (grade K) (forms K (j b)) :=
  inf_le_right.trans ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K (j b)) (P K))).trans inf_le_left)
private theorem axis_le_P (b : Bool) : V K b ≤ Proj.basicOpen (grade K) (P K) :=
  inf_le_right.trans ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K (j b)) (P K))).trans inf_le_right)

structure OriginalCobleDVRSecondPhysicalAxisChosenData (b : Bool) where
  r : OriginalCobleDVRSecondCentralPairIndex K v
  hV : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v r.U) ⁻¹ᵁ V K b
  hU : r.U.val ≤ (originalCobleDVRFirstProjection K v) ⁻¹ᵁ L K b
  hg : r.tg.val = originalCobleDVRFirstFixedSexticOnAffine K v (j b) r.U (L K b) le_rfl hU
  a : (D K v r.U)ˣ
  d : (D K v r.U)ˣ
  R : OriginalCobleDVRSecondWOrderedBinaryReadback K v r.U r.tτ r.tg
  hScale : let g := originalCobleDVRSecondAxisNativeRead K v r.U (V K b) hV
    let p := g (originalCobleGammaBinaryHomogeneousCoeff K (k b) 20
      (P K) (originalCobleGammaBranchPolynomialHomogeneous_grade K) (V K b) (axis_le_X K b))
    let A := g (originalCobleGammaBinaryHomogeneousCoeff K (k b) 6
      (forms K (j b)) (forms_grade K (j b)) (V K b) (axis_le_X K b))
    (a : D K v r.U)*p^2=A^6
  hDen : let g := originalCobleDVRSecondAxisNativeRead K v r.U (V K b) hV
    (d : D K v r.U)=g (originalCobleGammaEulerPoleValue K (k b) 0 (V K b) (axis_le_X K b))*
      g (originalCobleGammaEulerPoleValue K (k b) 1 (V K b) (axis_le_X K b))*
      g (originalCobleGammaEulerPoleValue K (k b) 2 (V K b) (axis_le_X K b))

theorem originalCobleDVRSecondPhysicalAxisChosenData_exists (b : Bool) (x : G K)
    (hx : x∈(originalCobleStrictTransformIsoSource K).hom ⁻¹ᵁ B K b)
    (hA : x∉(originalCobleStrictTransformIsoSource K).hom ⁻¹ᵁ Proj.basicOpen (grade K) (formA K)) :
    ∃ T : OriginalCobleDVRSecondPhysicalAxisChosenData K v b,
      originalCobleDVRSecondCenterInclusion K v x∈T.r.U.val := by
  obtain ⟨r,hr,hV,hU,hg⟩ := originalCobleDVRSecondActualAxis_native_pair_neighborhood K v b x hx hA
  obtain ⟨a,d,R,ha,hd,_,_⟩ := originalCobleDVRSecondW_physicalAxisEuler_exists K v r b hU hg
    (V K b) hV (axis_le_X K b) (axis_le_form K b) (axis_le_P K b)
  exact ⟨⟨r,hV,hU,hg,a,d,R,ha,hd⟩,hr⟩

abbrev originalCobleDVRSecondPhysicalAxisChosenRead (b : Bool)
    (T : OriginalCobleDVRSecondPhysicalAxisChosenData K v b) :=
  originalCobleDVRSecondAxisNativePolyRead K v T.r.U (V K b) T.hV (k b) (axis_le_X K b)

abbrev originalCobleDVRSecondPhysicalAxisChosenProjection (b : Bool)
    (T : OriginalCobleDVRSecondPhysicalAxisChosenData K v b) :=
  originalCobleDVRSecondW_axisEulerProjection K v T.r.U T.r.tτ T.r.tg T.R T.a
    ((originalCobleDVRSecondPhysicalAxisChosenRead K v b T)
      (originalCobleDVRSecondAxisEulerNumerator K b)*(↑(T.d⁻¹) : D K v T.r.U))
    (((originalCobleDVRSecondPhysicalAxisChosenRead K v b T) Polynomial.X)^2) b

theorem originalCobleDVRSecondPhysicalAxisChosenProjection_cartesian (b : Bool)
    (T : OriginalCobleDVRSecondPhysicalAxisChosenData K v b) :
    IsPullback (originalCobleDVRSecondPhysicalAxisChosenProjection K v b T)
      (pullback.fst (originalCobleDVRSecondCenterAffineChart K v T.r.U)
        (originalCobleDVRSecondGlobalWToGamma K v))
      (standardBinaryProjection K) (originalCobleDVRSecondCentreActualToK K v T.r.U) :=
  originalCobleDVRSecondW_axisEulerProjection_cartesian K v T.r.U T.r.tτ T.r.tg T.R T.a _ _ b

end EPIPaperISexticProj.E0AlgebraicSpecialization
