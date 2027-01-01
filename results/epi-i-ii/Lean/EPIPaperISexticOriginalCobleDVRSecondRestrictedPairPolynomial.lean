import EPIPaperISexticOriginalCobleDVRSecondNativeRestrictedIndex
import BiranIIOriginalTauFlatPowerTransfer

/-! An actual original regular τ-pair on a first affine remains the
actual pair on a smaller nonempty first affine. The native exceptional
τ-chart there is a polynomial over the same actual Γ quotient.
This also guarantees the further principal open at its native ratio
is genuinely nonempty whenever that Γ quotient is nontrivial. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart BiranII.OriginalTauFlatPowerTransfer
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev R (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom
private abbrev r {U V : (Y K v).affineOpens} (h : V≤U)
    (x : Y K v) (hx : x∈V.val) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondNativeRestrictedIndex K v h x hx t

theorem originalCobleDVRSecond_restricted_pair_polynomial
    {U V : (Y K v).affineOpens} (h : V≤U) (x : Y K v) (hx : x∈V.val)
    (t s : actualReesIndex (I K v U))
    (hI : I K v U=seamPairIdeal t.val s.val)
    (hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton t.val)) s.val)) :
    let t' := r K v h x hx t
    let s' := r K v h x hx s
    ∃ E : nativeExceptionalChartRing (I K v V) t' ≃+* (D K v V)[X],
      (∀ a : D K v V, E (nativeExceptionalChartBase (I K v V) t' a)=Polynomial.C a) ∧
      E (nativeExceptionalChartQuotient (I K v V) t' (reesChartRatio (I K v V) t' s'))=Polynomial.X := by
  let φ := ρ K v h
  let t' := r K v h x hx t
  let s' := r K v h x hx s
  let _ : IsDomain (R K v V) := originalCobleDVRFirst_nonempty_affine_sections_domain K v V x hx
  let _ : Algebra (R K v U) (R K v V) := φ.toAlgebra
  let _ : Module.Flat (R K v U) (R K v V) :=
    originalCobleDVRSecondAffineRestriction_flat K v h
  let J := Ideal.span (Set.singleton t.val)
  let J' := Ideal.span (Set.singleton t'.val)
  have hJ : J.map φ=J' := by
    change (Ideal.span (Set.singleton t.val)).map φ=Ideal.span (Set.singleton (φ t.val))
    rw [Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  have h' := flat_extension_quotient_scalar_regular (R K v V) J s.val hr
  change IsLeftRegular (Ideal.Quotient.mk (J.map φ) s'.val) at h'
  have hreg : IsLeftRegular (Ideal.Quotient.mk J' s'.val) := by
    rw [hJ] at h'
    exact h'
  have hgen : I K v V=seamPairIdeal t'.val s'.val := by
    calc
      _ = (I K v U).map φ := (originalCobleDVRSecondCentre_restriction_eq K v h).symm
      _ = (seamPairIdeal t.val s.val).map φ := congrArg (fun L => L.map φ) hI
      _ = _ := by
        change (Ideal.span ({t.val,s.val} : Set (R K v U))).map φ =
          Ideal.span ({φ t.val, φ s.val} : Set (R K v V))
        rw [Ideal.map_span]
        exact congrArg Ideal.span (Set.image_pair φ t.val s.val)
  have hregular (a : R K v V) (ha : s'.val*a∈J') : a∈J' := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz : Ideal.Quotient.mk J' s'.val*Ideal.Quotient.mk J' a=0 :=
      (map_mul (Ideal.Quotient.mk J') _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    exact hreg (hz.trans (mul_zero _).symm)
  exact nativeExceptionalChart_polynomial_of_actualPair (I K v V) t'.val s'.val hgen
    t' s' rfl rfl hregular

end EPIPaperISexticProj.E0AlgebraicSpecialization
