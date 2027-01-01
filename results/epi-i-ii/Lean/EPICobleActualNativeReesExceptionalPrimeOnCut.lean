import EPICobleActualNativeReesPolynomialEquiv
import EPICobleRadiusPolynomialPrime
import EPICobleRadiusAwayPrime

/-! The exception radius cuts out a prime ideal in either original
one-mark chart, and remains prime with exact contraction after inverting
the separator which is nonzero along that exceptional line. -/
noncomputable section
namespace EPIOneMarkedRees.NativePolynomial

open EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal

universe u
variable {K : Type u} [Field K]

theorem nativePolynomial_radiusIdeal_prime (p : K × K) (i : Fin 2) :
    (Ideal.span {nativeCoeff p i (markedGenerator p i)}).IsPrime := by
  let B := NativeChart p i
  let e : B ≃+* R K := nativePolynomialEquiv p i
  let r : B := nativeCoeff p i (markedGenerator p i)
  let z : R K := MvPolynomial.X (0 : Fin 2)
  have hZ : e r = z := nativePolynomialEquiv_radius p i
  have hz : (Ideal.span ({z} : Set (R K))).IsPrime :=
    EPI.CobleRadiusPrime.polynomial_radius_prime (K := K)
  exact @EPI.CobleRadiusPrime.span_prime_along_equiv B (R K)
    (inferInstance : CommRing B) (inferInstance : CommRing (R K)) e r z hZ hz

private abbrev radiusCutMap {B : Type u} [CommRing B] (d : B) : B →+* Localization.Away d :=
  algebraMap B (Localization.Away d)

theorem nativePolynomial_radiusIdeal_prime_and_nonmem_after_cut
    (p : K × K) (i : Fin 2) (s : R K) (G : NativeChart p i)
    (hs : nativeCoeff p i s ∉ Ideal.span {nativeCoeff p i (markedGenerator p i)})
    (hG : G ∉ Ideal.span {nativeCoeff p i (markedGenerator p i)}) :
    let B := NativeChart p i
    let L := Localization.Away (nativeCoeff p i s)
    let ρ : B →+* L := radiusCutMap (B := NativeChart p i) (nativeCoeff p i s)
    let P : Ideal L := Ideal.span {ρ (nativeCoeff p i (markedGenerator p i))}
    P.IsPrime ∧ ρ G ∉ P :=
  @EPI.CobleRadiusPrime.span_prime_and_nonmem_away (NativeChart p i)
    (inferInstance : CommRing (NativeChart p i))
    (nativeCoeff p i (markedGenerator p i)) (nativeCoeff p i s) G
    (nativePolynomial_radiusIdeal_prime p i) hs hG

end EPIOneMarkedRees.NativePolynomial
