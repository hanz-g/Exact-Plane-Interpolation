import EPIPaperISexticActualAChartFiniteCore
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Paper I §13.6: the native polynomial map and its germ on the original
normalization A chart. No semilocal branch map or marked B ring is used. -/
noncomputable section

open AlgebraicGeometry
open scoped Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

/-- Pull polynomials in the genuine X/Z parameter into the actual A chart. -/
def actualAChartXZPolynomial : K[X] →ₐ[K] SrcA K :=
  (zToAAlg K).comp (zPoly K)

theorem actualAChartXZPolynomial_X :
    actualAChartXZPolynomial K (Polynomial.X : K[X]) = aChartT K := by
  change (zToA K) (Polynomial.aeval (zCoord K) (Polynomial.X : K[X])) =
    (zToA K) (zCoord K)
  exact congrArg (zToA K) (Polynomial.aeval_X (zCoord K))

/-- The polynomial germ at the given prime of that very affine A chart. -/
def actualAChartXZPolynomialGerm (p : PrimeSpectrum (SrcA K)) :
    K[X] →+* Localization.AtPrime p.asIdeal :=
  (algebraMap (SrcA K) (Localization.AtPrime p.asIdeal)).comp
    (actualAChartXZPolynomial K).toRingHom

theorem actualAChartXZPolynomialGerm_X (p : PrimeSpectrum (SrcA K)) :
    actualAChartXZPolynomialGerm K p (Polynomial.X : K[X]) =
      algebraMap (SrcA K) (Localization.AtPrime p.asIdeal) (aChartT K) :=
  congrArg (algebraMap (SrcA K) (Localization.AtPrime p.asIdeal))
    (actualAChartXZPolynomial_X K)

/-- The evaluated polynomial uses the same coefficient field and same actual
A-chart parameter, not merely the image of the corresponding point in Q. -/
theorem actualAChartXZPolynomial_at_parameter
    (e : SrcA K →ₐ[K] K) (a : K) (ha : e (aChartT K) = a) :
    e.comp (actualAChartXZPolynomial K) = Polynomial.aeval a := by
  apply Polynomial.algHom_ext
  change e (actualAChartXZPolynomial K (Polynomial.X : K[X])) =
    Polynomial.aeval a (Polynomial.X : K[X])
  rw [actualAChartXZPolynomial_X K, ha, Polynomial.aeval_X]

/-- Same value of the actual X/Z coordinate means the same K-valued
point of this actual A chart, by the actual localization away from X/Z. -/
theorem actualAChartXZ_same_parameter_hom (f g : SrcA K →ₐ[K] K)
    (h : f (aChartT K) = g (aChartT K)) : f = g := by
  let : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  let : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  have hP : f.comp (actualAChartXZPolynomial K) = g.comp (actualAChartXZPolynomial K) :=
    (actualAChartXZPolynomial_at_parameter K f (g (aChartT K)) h).trans
      (actualAChartXZPolynomial_at_parameter K g (g (aChartT K)) rfl).symm
  have hZ : f.toRingHom.comp (algebraMap (SrcZ K) (SrcA K)) =
      g.toRingHom.comp (algebraMap (SrcZ K) (SrcA K)) := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := zPoly_surjective K z
    change (f.comp (actualAChartXZPolynomial K)) p =
      (g.comp (actualAChartXZPolynomial K)) p
    exact DFunLike.congr_fun hP p
  have hh : f.toRingHom = g.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (zCoord K)) hZ
  exact DFunLike.ext f g (RingHom.congr_fun hh)

theorem actualAChartXZ_same_parameter_Spec (f g : SrcA K →ₐ[K] K)
    (h : f (aChartT K) = g (aChartT K)) :
    Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) :=
  congrArg (fun e : SrcA K →ₐ[K] K => Spec.map (CommRingCat.ofHom e.toRingHom))
    (actualAChartXZ_same_parameter_hom K f g h)

end EPIPaperISexticProj
