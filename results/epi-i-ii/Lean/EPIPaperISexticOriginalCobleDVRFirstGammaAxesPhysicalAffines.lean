import EPIPaperISexticOriginalCobleDVRFirstGammaAxisPlaneReadback

/-! Outside the whole Γ_A, each of the actual binary axes is covered by
first-family affines on the true puncture, keeping the original plane B/C
index and the exact original conductor-polynomial unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev h := (originalCobleStrictTransformIsoSource K).hom
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev g := originalCobleActualStrictTransformInclusion K
private abbrev d (z : Poly K) : (G K).Opens := (h K) ⁻¹ᵁ Proj.basicOpen (grade K) z
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev V (j : Fin 3) :=
  Proj.basicOpen (originalCobleDVRPlaneGrading K) (MvPolynomial.X j : MvPolynomial (Fin 3) (PowerSeries K))

private theorem exact_axis_refinement (j : Fin 3) (z : Poly K) (x : G K)
    (hx : x∈d K z) (hx₀ : x∈d K (forms K j*P K))
    (hp : g K x∈originalCobleOldDensePuncture K) :
    ∃ U : (Y K v).affineOpens, i K v x∈U.val ∧ U.val≤(p K v) ⁻¹ᵁ V K j ∧
      (originalCobleDVROldToFirst K v) ⁻¹ᵁ U.val≤originalCobleOldDensePuncture K ∧
      (i K v) ⁻¹ᵁ U.val≤d K z⊓d K (forms K j*P K) := by
  have hs : d K (forms K j*P K) ≤ d K (forms K j) :=
    (h K).preimage_mono ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K j) (P K))).trans inf_le_left)
  have hxP : i K v x∈(p K v) ⁻¹ᵁ V K j := by
    apply (Scheme.Hom.mem_preimage (i K v)).mp
    exact (congrArg (fun B : (G K).Opens => x∈B)
      (originalCobleDVRFirstGamma_actual_relativePlane_coordinate_preimage K v j)).mpr (hs hx₀)
  exact originalCobleDVRFirst_common_affine_near_actual_Gamma_axis K v x
    (d K z⊓d K (forms K j*P K)) (V K j) ⟨hx,hx₀⟩
    ((Scheme.Hom.mem_preimage (i K v)).mpr hxP) hp

theorem originalCobleDVRFirst_finite_axis_off_GammaA_actual_affine (x : G K)
    (hx : x∈d K (coordZ K)) (hA : x∉d K (formA K)) :
    ∃ U : (Y K v).affineOpens, i K v x∈U.val ∧ U.val≤(p K v) ⁻¹ᵁ V K 2 ∧
      (originalCobleDVROldToFirst K v) ⁻¹ᵁ U.val≤originalCobleOldDensePuncture K ∧
      (i K v) ⁻¹ᵁ U.val≤d K (coordZ K)⊓d K (formC K*P K) := by
  have hm := originalCobleGammaAxisCover_finite_actual_punctured_plane_chart K hx
  rcases hm with ha | ⟨hb,hp⟩
  · exact (hA ha).elim
  · exact exact_axis_refinement K v 2 (coordZ K) x hx hb ((Scheme.Hom.mem_preimage (g K)).mp hp)

theorem originalCobleDVRFirst_infinite_axis_off_GammaA_actual_affine (x : G K)
    (hx : x∈d K (coordX K)) (hA : x∉d K (formA K)) :
    ∃ U : (Y K v).affineOpens, i K v x∈U.val ∧ U.val≤(p K v) ⁻¹ᵁ V K 1 ∧
      (originalCobleDVROldToFirst K v) ⁻¹ᵁ U.val≤originalCobleOldDensePuncture K ∧
      (i K v) ⁻¹ᵁ U.val≤d K (coordX K)⊓d K (formB K*P K) := by
  have hm := originalCobleGammaAxisCover_infinite_actual_punctured_plane_chart K hx
  rcases hm with ha | ⟨hb,hp⟩
  · exact (hA ha).elim
  · exact exact_axis_refinement K v 1 (coordX K) x hx hb ((Scheme.Hom.mem_preimage (g K)).mp hp)

end EPIPaperISexticProj.E0AlgebraicSpecialization
