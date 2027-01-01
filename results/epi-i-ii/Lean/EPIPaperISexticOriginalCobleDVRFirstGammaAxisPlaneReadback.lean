import EPIPaperISexticOriginalCobleDVRFirstGammaAxisAffine

/-! The actual first-plane projection on Γ pulls a relative coordinate
opening back to the identical original sextic coordinate opening.
Consequently each of the literal finite and infinite punctured axis
pieces has true first-family affine refinements. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev g := originalCobleActualStrictTransformInclusion K
private abbrev h := (originalCobleStrictTransformIsoSource K).hom
private abbrev f := literalSexticOriginalToPlane K
private abbrev c := originalCobleDVRPlaneCut K
private abbrev X (j : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X j
private abbrev D (j : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K) (X K j)
private abbrev A (j : Fin 3) : (G K).Opens :=
  (h K) ⁻¹ᵁ Proj.basicOpen (grade K) (forms K j)
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev B (j : Fin 3) : (G K).Opens :=
  (h K) ⁻¹ᵁ Proj.basicOpen (grade K) (forms K j * P K)

theorem originalCobleDVRFirstGamma_actual_relativePlane_coordinate_preimage (j : Fin 3) :
    (i K v) ⁻¹ᵁ ((p K v) ⁻¹ᵁ D K j) = A K j := by
  let j₀ := originalCobleDVROldToFirst K v
  let p₀ := originalCobleGluedOldProjection K
  let Q := literalSexticOriginalQuotientToPlane K
  have h₀ : h K ≫ f K = g K ≫ p₀ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ Q) (originalCobleStrictTransformIsoSource_over_curve K)).trans
        (originalCobleActualStrictTransformToCurve_over_plane K))
  have h₁ : i K v ≫ p K v = (h K ≫ f K) ≫ c K := by
    change (g K ≫ j₀) ≫ p K v = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => g K ≫ z) (originalCobleDVROldToFirst_over_plane K v)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ c K) h₀.symm)))
  have hc : (c K) ⁻¹ᵁ D K j = Proj.basicOpen (planeGrade K) (planeY K j) := by
    change Proj.basicOpen (planeGrade K) ((originalCobleDVRPlaneGradedCut K) (X K j)) =
      Proj.basicOpen (planeGrade K) (planeY K j)
    exact congrArg (Proj.basicOpen (planeGrade K)) (MvPolynomial.map_X (PowerSeries.constantCoeff (R := K)) j)
  calc
    _ = (i K v ≫ p K v) ⁻¹ᵁ D K j := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = ((h K ≫ f K) ≫ c K) ⁻¹ᵁ D K j := congrArg (fun z => z ⁻¹ᵁ D K j) h₁
    _ = (h K ≫ f K) ⁻¹ᵁ ((c K) ⁻¹ᵁ D K j) := Scheme.Hom.comp_preimage _ _ _
    _ = (h K ≫ f K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K j) :=
      congrArg (fun T => (h K ≫ f K) ⁻¹ᵁ T) hc
    _ = (h K) ⁻¹ᵁ ((f K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K j)) :=
      Scheme.Hom.comp_preimage _ _ _
    _ = _ := congrArg (fun T => (h K) ⁻¹ᵁ T) (literalSexticOriginalToPlane_full_preimage K j)

theorem originalCobleDVRFirst_actual_affine_refines_punctured_axis_piece (j : Fin 3)
    (x : G K) (hx : x ∈ B K j) (hP : (g K) x ∈ originalCobleOldDensePuncture K) :
    ∃ U : (Y K v).affineOpens, (i K v) x∈U.val ∧ U.val≤(p K v) ⁻¹ᵁ D K j ∧
      (originalCobleDVROldToFirst K v) ⁻¹ᵁ U.val≤originalCobleOldDensePuncture K ∧
      (i K v) ⁻¹ᵁ U.val≤B K j := by
  have hsub : B K j ≤ A K j :=
    (h K).preimage_mono
      ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K j) (P K))).trans inf_le_left)
  exact originalCobleDVRFirst_common_affine_near_actual_Gamma_axis K v x (B K j) (D K j)
    hx ((congrArg (fun W : (G K).Opens => x∈W)
      (originalCobleDVRFirstGamma_actual_relativePlane_coordinate_preimage K v j)).mpr (hsub hx)) hP

end EPIPaperISexticProj.E0AlgebraicSpecialization
