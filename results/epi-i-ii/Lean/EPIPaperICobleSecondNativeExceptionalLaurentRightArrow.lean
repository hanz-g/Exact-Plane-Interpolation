import EPIPaperICobleSecondNativeExceptionalReducedScalarRatio

/-! Both affine-line coordinate restrictions map into the same genuine
reduced native overlap ring. The right arrow is the literal Laurent
inversion, using the same Laurent map as the left arrow. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

abbrev exceptionalLaurentInverse (D : Type u) [CommRing D] :
    D[X] →+* Localization.Away (Polynomial.X : D[X]) :=
  Polynomial.eval₂RingHom
    ((algebraMap (D[X]) (Localization.Away (Polynomial.X : D[X]))).comp Polynomial.C)
    (IsLocalization.Away.invSelf (Polynomial.X : D[X]))

theorem nativeExceptionalOverlap_laurent_rightArrow
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : nativeExceptionalChartRing I s ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (nativeExceptionalChartBase I s c) = Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X)
    (hfX : f (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = Polynomial.X) :
    let P := (A ⧸ I)[X]
    let T := Localization.Away (Polynomial.X : P)
    let C := reesOverlap I t s ⧸ nativeExceptionalOverlapIdeal I t s
    ∃ Q : T →+* C,
      Q.comp (algebraMap P T) = (nativeExceptionalOverlapLeft I t s).comp e.symm.toRingHom ∧
      Q.comp (exceptionalLaurentInverse (A ⧸ I)) =
        (nativeExceptionalOverlapRight I t s).comp f.symm.toRingHom := by
  let R := A ⧸ I
  let P := R[X]
  let x : P := Polynomial.X
  let T := Localization.Away x
  let C := reesOverlap I t s ⧸ nativeExceptionalOverlapIdeal I t s
  let a : P →+* T := algebraMap P T
  let b : P →+* T := exceptionalLaurentInverse R
  let l : P →+* C := (nativeExceptionalOverlapLeft I t s).comp e.symm.toRingHom
  let r : P →+* C := (nativeExceptionalOverlapRight I t s).comp f.symm.toRingHom
  obtain ⟨hCoeff,hProd⟩ :=
    nativeExceptionalOverlap_constants_and_reciprocal_X I t s e f he hf heX hfX
  have hc (z : R) : l (Polynomial.C z) = r (Polynomial.C z) := hCoeff z
  have hX : l x * r x = 1 := hProd
  have hUnit : IsUnit (l x) := IsUnit.of_mul_eq_one (r x) hX
  let Q : T →+* C := IsLocalization.Away.lift x hUnit
  have hQ (z : P) : Q (a z) = l z := IsLocalization.Away.lift_eq x hUnit z
  refine ⟨Q,RingHom.ext hQ,?_⟩
  apply Polynomial.ringHom_ext
  · intro z
    change Q (b (Polynomial.C z)) = r (Polynomial.C z)
    have hb : b (Polynomial.C z) = a (Polynomial.C z) := Polynomial.eval₂_C _ _
    exact (congrArg Q hb).trans ((hQ _).trans (hc z))
  · let w : T := IsLocalization.Away.invSelf x
    have hb : b x = w := Polynomial.eval₂_X _ _
    have hW : a x * w = 1 := IsLocalization.Away.mul_invSelf x
    have hQW : l x * Q w = 1 := by
      calc
        _ = Q (a x) * Q w := congrArg (fun z : C => z * Q w) (hQ x).symm
        _ = Q (a x * w) := (map_mul Q (a x) w).symm
        _ = Q 1 := congrArg Q hW
        _ = 1 := map_one Q
    have hInv : Q w = r x := by
      calc
        _ = 1 * Q w := (one_mul _).symm
        _ = (r x * l x) * Q w :=
          congrArg (fun z : C => z * Q w) ((mul_comm (r x) (l x)).trans hX).symm
        _ = r x * (l x * Q w) := mul_assoc _ _ _
        _ = r x * 1 := congrArg (fun z : C => r x * z) hQW
        _ = _ := mul_one _
    change Q (b x) = r x
    exact (congrArg Q hb).trans hInv

end EPIPaperI.CobleSecondBlowupChart
