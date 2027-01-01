import EPIPaperISexticOriginalBinaryProjDenominatorOpen
import EPIPaperISexticOriginalSourceFractionBasicOpen
import EPIPaperISexticOriginalBinaryProjActualRegularLocus
import EPIOriginalNormalizationOneFinitePole

/-! Pure pole terms in one of the two actual standard charts. Both
regularity conclusions are in the image of the original scheme stalk. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (grade K)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjPolynomialFraction_regular
    (i : Fin 2) (p q : K[X]) (x : P K)
    (hx : x ∈ originalBinaryProjPolynomialDenominatorOpen K i q) :
    originalBinaryProjRatFuncEquiv K i
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ∈
      originalBinaryProjRegularSubring K x := by
  let U := originalBinaryProjParameterOpen K i
  let e := originalBinaryProjPolynomialSectionsIso K i
  let f := originalBinaryProjRatFuncEquiv K i
  let j := algebraMap K[X] (RatFunc K)
  let W := originalBinaryProjPolynomialDenominatorOpen K i q
  have hx' : x ∈ (P K).basicOpen (e.hom q) := hx
  obtain ⟨hW, hU, b, hb⟩ :=
    originalBinaryProj_fraction_section_on_basicOpen K U (e.hom p) (e.hom q) x hx'
  have hp : f (j p) = (P K).presheaf.germ U (genericPoint (P K)) hU (e.hom p) :=
    originalBinaryProjRatFuncEquiv_polynomial K i p
  have hq : f (j q) = (P K).presheaf.germ U (genericPoint (P K)) hU (e.hom q) :=
    originalBinaryProjRatFuncEquiv_polynomial K i q
  refine (originalBinaryProjRegularSubring_mem_iff K x _).mpr ⟨W, hx, hW, b, hb.trans ?_⟩
  exact (congrArg₂ (fun a b : (P K).functionField => a / b) hp.symm hq.symm).trans
    (map_div₀ f (j p) (j q)).symm

def originalBinaryProjPurePole (i : Fin 2) (a : K) (n : ℕ) (h : K[X]) : (P K).functionField :=
  originalBinaryProjRatFuncEquiv K i
    (algebraMap K[X] (RatFunc K) h /
      algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C a)^n))

theorem originalBinaryProjPurePole_regular_at_other_coordinate
    (i : Fin 2) (x : PrimeSpectrum K[X]) (a b : K) (n : ℕ) (h : K[X])
    (hx : ∀ p : K[X], p ∈ x.asIdeal ↔ p.eval b = 0) (hab : b ≠ a) :
    originalBinaryProjPurePole K i a n h ∈
      originalBinaryProjRegularSubring K (originalBinaryProjPolynomialSpec K i x) := by
  apply originalBinaryProjPolynomialFraction_regular K i h ((Polynomial.X - Polynomial.C a)^n)
  exact (originalBinaryProjPolynomialDenominator_mem_of_coordinate K i x b hx _).mpr
    (EPIOriginalPrincipalParts.oneFinitePole_denominator_at_other a b n hab)

theorem originalBinaryProjPurePole_exists_regular_remainder
    (i : Fin 2) (x : PrimeSpectrum K[X]) (a : K)
    (hx : ∀ p : K[X], p ∈ x.asIdeal ↔ p.eval a = 0) (r : (P K).functionField) :
    ∃ (n : ℕ) (h : K[X]), (h = 0 ∨ h.natDegree < n) ∧
      r - originalBinaryProjPurePole K i a n h ∈
        originalBinaryProjRegularSubring K (originalBinaryProjPolynomialSpec K i x) := by
  let e := originalBinaryProjRatFuncEquiv K i
  let j := algebraMap K[X] (RatFunc K)
  obtain ⟨n, h, p, q, hq, hh, hr⟩ := EPIOriginalPrincipalParts.ratFunc_oneFinitePole a (e.symm r)
  let d : K[X] := (Polynomial.X - Polynomial.C a)^n
  change e.symm r = j h / j d + j p / j q at hr
  have he : r = originalBinaryProjPurePole K i a n h + e (j p / j q) :=
    (e.apply_symm_apply r).symm.trans ((congrArg e hr).trans (map_add e _ _))
  have hd : r - originalBinaryProjPurePole K i a n h = e (j p / j q) :=
    sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
  have hreg : e (j p / j q) ∈
      originalBinaryProjRegularSubring K (originalBinaryProjPolynomialSpec K i x) :=
    originalBinaryProjPolynomialFraction_regular K i p q _
      ((originalBinaryProjPolynomialDenominator_mem_of_coordinate K i x a hx _).mpr hq)
  exact ⟨n, h, hh, hd.symm ▸ hreg⟩

end EPIPaperISexticProj
