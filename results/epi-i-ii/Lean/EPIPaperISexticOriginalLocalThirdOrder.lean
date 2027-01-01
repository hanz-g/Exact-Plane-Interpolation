import EPIPaperISexticOriginalTaylorCoefficientReadback
import EPIPaperISexticOriginalY0PlaneLocalCore

/-! Ambient piece of the original Y₀ local third-order candidate. The core supplies the
identical original localization and residual map. Uses the same equation, coordinate order and
tangent determinant. The independent curve-side cubic tail is not needed in this module. -/
noncomputable section
namespace EPIPaperISexticProj

universe u w
variable (K : Type u) [Field K] (a : K) (ha : IsUnit a)

/-- Centering uses the residue of the actual quotient coordinates at the original mark. -/
def literalOriginalY0LocalCentered {S : Type w} [CommRing S]
    (e : AffPlane K →+* S) (j : Fin 2) : S :=
  e (MvPolynomial.X j) -
    e (MvPolynomial.C (literalOriginalE0CenterCoord K a ha j))

theorem literalOriginalY0Local_centered_mem {S : Type w} [CommRing S]
    (e : AffPlane K →+* S) (r : S →+* K) (h : r.comp e = literalOriginalY0PlaneResidue K a ha)
    (j : Fin 2) : literalOriginalY0LocalCentered K a ha e j ∈ r.ker := by
  rw [RingHom.mem_ker, literalOriginalY0LocalCentered, map_sub]
  have hx : r (e (MvPolynomial.X j)) = literalOriginalE0CenterCoord K a ha j :=
    RingHom.congr_fun h (MvPolynomial.X j)
  have hc (c : K) : r (e (MvPolynomial.C c)) = c :=
    (RingHom.congr_fun h (MvPolynomial.C c)).trans
      (actualAffineImageParamRead_scalar K a ha c)
  exact sub_eq_zero.mpr (hx.trans (hc _).symm)

private theorem literalOriginalY0Local_quadratic_remainder {S : Type w} [CommRing S]
    (e : AffPlane K →+* S) (r : S →+* K)
    (h : r.comp e = literalOriginalY0PlaneResidue K a ha)
    (g₀ : literalOriginalY0Gradient K (literalOriginalE0CenterCoord K a ha 0)
      (literalOriginalE0CenterCoord K a ha 1) 0 = 0)
    (g₁ : literalOriginalY0Gradient K (literalOriginalE0CenterCoord K a ha 0)
      (literalOriginalE0CenterCoord K a ha 1) 1 = 0) :
    let u := literalOriginalE0CenterCoord K a ha 0
    let v := literalOriginalE0CenterCoord K a ha 1
    let x := literalOriginalY0LocalCentered K a ha e 0
    let y := literalOriginalY0LocalCentered K a ha e 1
    e (literalOriginalY0Equation K) -
      literalOriginalY0Quadratic (e (MvPolynomial.C u)) (e (MvPolynomial.C v)) x y ∈ r.ker^3 := by
  let u := literalOriginalE0CenterCoord K a ha 0
  let v := literalOriginalE0CenterCoord K a ha 1
  let x := literalOriginalY0LocalCentered K a ha e 0
  let y := literalOriginalY0LocalCentered K a ha e 1
  let c := e.comp MvPolynomial.C
  have h0 : literalOriginalY0Scalar u v = 0 := by
    have he := literalOriginalY0Equation_map K (literalOriginalY0PlaneResidue K a ha)
    change literalOriginalY0PlaneResidue K a ha (literalOriginalY0Equation K) =
      literalOriginalY0Scalar u v at he
    have hz : literalOriginalY0PlaneResidue K a ha (literalOriginalY0Equation K) = 0 := by
      rw [literalOriginalY0PlaneResidue, RingHom.comp_apply,
        literalOriginalY0Equation_class_zero, map_zero]
    exact he.symm.trans hz
  have hU := (literalOriginalY0LinearU_read K u v).symm.trans g₀
  have hV := (literalOriginalY0LinearV_read K u v).symm.trans g₁
  have h0' : literalOriginalY0Scalar (c u) (c v) = 0 := by
    have he := congrArg c h0
    simpa only [literalOriginalY0Scalar, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero]
      using he
  have hU' : literalOriginalY0LinearU (c u) (c v) = 0 := by
    have he := congrArg c hU
    simpa only [literalOriginalY0LinearU, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero]
      using he
  have hV' : literalOriginalY0LinearV (c u) (c v) = 0 := by
    have he := congrArg c hV
    simpa only [literalOriginalY0LinearV, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero]
      using he
  have ex : c u+x = e (MvPolynomial.X (0 : Fin 2)) := by
    change e (MvPolynomial.C u) + (e (MvPolynomial.X (0 : Fin 2)) - e (MvPolynomial.C u)) = _
    ring
  have ey : c v+y = e (MvPolynomial.X (1 : Fin 2)) := by
    change e (MvPolynomial.C v) + (e (MvPolynomial.X (1 : Fin 2)) - e (MvPolynomial.C v)) = _
    ring
  have hm := literalOriginalY0Taylor2_mem_cube r.ker (c u) (c v) x y
    (literalOriginalY0Local_centered_mem K a ha e r h 0)
    (literalOriginalY0Local_centered_mem K a ha e r h 1)
  have hF : literalOriginalY0Scalar (e (MvPolynomial.X (0 : Fin 2)))
      (e (MvPolynomial.X (1 : Fin 2))) = e (literalOriginalY0Equation K) :=
    (literalOriginalY0Equation_map K e).symm
  rw [ex, ey, hF, h0', hU', hV'] at hm
  change e (literalOriginalY0Equation K) - literalOriginalY0Quadratic (c u) (c v) x y ∈ r.ker^3
  simpa only [zero_mul, zero_add] using hm

theorem literalOriginalY0PlaneLocal_thirdOrder_atPair (b : K) (hb : IsUnit b)
    (hmatch : actualAffineImageParamRead K a ha = actualAffineImageParamRead K b hb)
    (hdet : actualAffineImageJetCoefficient K a ha 0 * actualAffineImageJetCoefficient K b hb 1 -
      actualAffineImageJetCoefficient K b hb 0 * actualAffineImageJetCoefficient K a ha 1 ≠ 0) :
    let P := LiteralOriginalY0PlaneLocal K a ha
    let e := algebraMap (AffPlane K) P
    let u := literalOriginalE0CenterCoord K a ha 0
    let v := literalOriginalE0CenterCoord K a ha 1
    let x := literalOriginalY0LocalCentered K a ha e 0
    let y := literalOriginalY0LocalCentered K a ha e 1
    e (literalOriginalY0Equation K) -
      literalOriginalY0Quadratic (e (MvPolynomial.C u)) (e (MvPolynomial.C v)) x y ∈
        (IsLocalRing.maximalIdeal P)^3 := by
  have hg := literalOriginalY0Gradient_zero_of_matchedPair K a b ha hb hmatch hdet
  have ht := literalOriginalY0Local_quadratic_remainder K a ha
    (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha))
    (literalOriginalY0PlaneLocalRead K a ha)
    (literalOriginalY0PlaneLocalRead_base K a ha) hg.1 hg.2
  rw [literalOriginalY0PlaneLocalRead_ker] at ht
  exact ht

end EPIPaperISexticProj
