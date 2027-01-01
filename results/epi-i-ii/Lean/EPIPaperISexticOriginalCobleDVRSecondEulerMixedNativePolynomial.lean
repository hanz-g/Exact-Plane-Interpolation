import EPIPaperISexticOriginalCobleDVRSecondEulerMixedTauIndices
import EPIPaperISexticOriginalCobleDVRSecondRestrictedPairPolynomial
import EPIPaperISexticOriginalCobleStrictTransformIntegralFromPuncture

/-! The actual common τ-chart is polynomial over the integral original
Γ quotient. The polynomial witness is taken from the *chosen physical
axis* pair after genuine flat restriction, not from a formal auxiliary
coordinate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev D (V : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) V
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)

theorem originalCobleDVRSecondEuler_common_native_centre_domain
    (V : (Y K).affineOpens) (x : G K) (hx : i K x∈V.val) : IsDomain (D K V) := by
  let R := CommRingCat.of (D K V)
  let j := originalCobleDVRSecondCenterAffineChart K (v K) V
  let _ : IsIntegral (G K) := originalCobleActualStrictTransform_isIntegral_fromPuncture K
  let _ : IsOpenImmersion j := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K (v K) V
  have hR : x∈Set.range j :=
    (congrArg (fun O : Set (G K) => x∈O) (originalCobleDVRSecondCenterAffineChart_range K (v K) V)).mpr hx
  obtain ⟨y,_⟩ := hR
  let _ : Nonempty (Spec R) := ⟨y⟩
  exact (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion j)

variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
variable (V : (Y K).affineOpens) (h : V≤T.r.U) (x : G K) (hx : i K x∈V.val)
private abbrev t := originalCobleDVRSecondEulerMixedTauIndex K b T V h x hx
private abbrev F := originalCobleDVRSecondEulerMixedAxisIndex K b T V h x hx
private abbrev N := nativeExceptionalChartRing (I K V) (t K b T V h x hx)

theorem originalCobleDVRSecondEuler_mixed_native_tau_polynomial :
    ∃ E : N K b T V h x hx ≃+* (D K V)[X],
      (∀ a : D K V, E (nativeExceptionalChartBase (I K V) (t K b T V h x hx) a)=Polynomial.C a) ∧
      E (nativeExceptionalChartQuotient (I K V) (t K b T V h x hx)
        (reesChartRatio (I K V) (t K b T V h x hx) (F K b T V h x hx)))=Polynomial.X := by
  let J := Ideal.span (Set.singleton T.r.tτ.val)
  have hreg : IsLeftRegular (Ideal.Quotient.mk J T.r.tg.val) := by
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hz : Ideal.Quotient.mk J (T.r.tg.val*a)=0 :=
      (map_mul (Ideal.Quotient.mk J) _ _).trans hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (T.r.g_regular a (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  exact originalCobleDVRSecond_restricted_pair_polynomial K (v K) h (i K x) hx
    T.r.tτ T.r.tg T.r.pair hreg

theorem originalCobleDVRSecondEuler_mixed_native_tau_domain : IsDomain (N K b T V h x hx) := by
  let _ : IsDomain (D K V) := originalCobleDVRSecondEuler_common_native_centre_domain K V x hx
  obtain ⟨E,_,_⟩ := originalCobleDVRSecondEuler_mixed_native_tau_polynomial K b T V h x hx
  exact E.toMulEquiv.isDomain _

end EPIPaperISexticProj.E0AlgebraicSpecialization
