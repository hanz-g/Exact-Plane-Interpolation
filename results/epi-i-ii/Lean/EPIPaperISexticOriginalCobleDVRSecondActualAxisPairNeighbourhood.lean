import EPIPaperISexticOriginalCobleDVRSecondAxisNativeRange
import EPIPaperISexticOriginalCobleDVRSecondWPhysicalAxisEuler

/-! The actual points omitted by Γ_A on the two binary axes have
genuine original first-family native regular pair neighborhoods.  The
fixed sextic denominator and the binary conductor-complement opening
are preserved in this single witness. -/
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
private abbrev d (z : Poly K) := Proj.basicOpen (grade K) z
private abbrev q (j : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X j : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev j (b : Bool) : Fin 3 := if b then 1 else 2
private abbrev z (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K

abbrev originalCobleDVRSecondPhysicalAxisBaseOpen (b : Bool) : (Proj (grade K)).Opens :=
  d K (MvPolynomial.X (z b)) ⊓ d K (forms K (j b)*P K)

theorem originalCobleDVRSecondActualAxis_native_pair_neighborhood
    (b : Bool) (x : G K)
    (hx : x∈(h K) ⁻¹ᵁ d K (MvPolynomial.X (z b))) (hA : x∉(h K) ⁻¹ᵁ d K (formA K)) :
    ∃ r : OriginalCobleDVRSecondCentralPairIndex K v,
      i K v x∈r.U.val ∧
      (⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K v r.U) ⁻¹ᵁ
        originalCobleDVRSecondPhysicalAxisBaseOpen K b) ∧
      ∃ hU : r.U.val≤(p K v) ⁻¹ᵁ q K (j b),
        r.tg.val = originalCobleDVRFirstFixedSexticOnAffine K v (j b) r.U (q K (j b)) le_rfl hU := by
  have hOld : ∃ U : (Y K v).affineOpens, i K v x∈U.val ∧
      U.val≤(p K v) ⁻¹ᵁ q K (j b) ∧
      (originalCobleDVROldToFirst K v) ⁻¹ᵁ U.val≤originalCobleOldDensePuncture K ∧
      (i K v) ⁻¹ᵁ U.val≤(h K) ⁻¹ᵁ d K (MvPolynomial.X (z b)) ⊓
        (h K) ⁻¹ᵁ d K (forms K (j b)*P K) := by
    cases b
    · exact originalCobleDVRFirst_finite_axis_off_GammaA_actual_affine K v x hx hA
    · exact originalCobleDVRFirst_infinite_axis_off_GammaA_actual_affine K v x hx hA
  obtain ⟨U,hxU,hU,hP,hG⟩ := hOld
  have hP₀ : (originalCobleDVRSecondAffineOldOpen K v U).val≤originalCobleOldPuncturedOpen K := hP
  obtain ⟨r,hr,hF⟩ := originalCobleDVRSecond_actual_punctured_axis_fixedF_pair K v (j b) U x hxU hU hP₀
  subst U
  have hG' : (i K v) ⁻¹ᵁ r.U.val≤(h K) ⁻¹ᵁ originalCobleDVRSecondPhysicalAxisBaseOpen K b :=
    hG.trans (le_of_eq ((h K).preimage_inf).symm)
  have hV := (originalCobleDVRSecondAxisNativeToBinary_range_iff K v r.U
    (originalCobleDVRSecondPhysicalAxisBaseOpen K b)).mpr hG'
  exact ⟨r,hxU,hV,hU,hF⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
