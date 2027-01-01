import EPIPaperISexticOriginalCubicRemainder
import EPIPaperISexticOriginalMatchedGradient
import EPIPaperISexticOriginalHessianReadback

/-! Read the constant, linear and quadratic parts of the cubic remainder on
the same actual F(1,U,V) used by the marked-image and Hessian modules. -/
noncomputable section
namespace EPIPaperISexticProj

universe u w
variable (K : Type u) [Field K]
private abbrev X : AffPlane K := MvPolynomial.X (0 : Fin 2)
private abbrev Y : AffPlane K := MvPolynomial.X (1 : Fin 2)
private abbrev C : K →+* AffPlane K := MvPolynomial.C

theorem literalOriginalY0Equation_eq_hessianEquation :
    literalOriginalY0Equation K = literalSexticAffineEquation K := rfl

private theorem originalEquation_polynomial :
    literalOriginalY0Equation K =
      (X K)^2*(Y K)^4 - C K 62742241*(X K)^5 - (Y K)^5 +
        C K 64825464*(X K)^3*Y K - C K 2083136*X K*(Y K)^2 - C K 5277319168 := by
  have hF : literalSexticImplicitEquation K =
      (planeY K 1)^2*(planeY K 2)^4 - 62742241*(planeY K 0)*(planeY K 1)^5 -
        (planeY K 0)*(planeY K 2)^5 + 64825464*(planeY K 0)^2*(planeY K 1)^3*(planeY K 2) -
        2083136*(planeY K 0)^3*(planeY K 1)*(planeY K 2)^2 - 5277319168*(planeY K 0)^6 := rfl
  let e := literalOriginalY0Dehom K
  have e₀ : e (planeY K 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have e₁ : e (planeY K 1) = X K := MvPolynomial.eval₂Hom_X' _ _ _
  have e₂ : e (planeY K 2) = Y K := MvPolynomial.eval₂Hom_X' _ _ _
  change e (literalSexticImplicitEquation K) = _
  simp only [hF, map_add, map_sub, map_mul, map_pow, map_ofNat, e₀, e₁, e₂,
    one_pow, one_mul, mul_one]

theorem literalOriginalY0Equation_map {S : Type w} [CommRing S] (f : AffPlane K →+* S) :
    f (literalOriginalY0Equation K) = literalOriginalY0Scalar (f (X K)) (f (Y K)) := by
  have e₁ : f (C K 62742241) = 62742241 := map_ofNat (f.comp (C K)) _
  have e₂ : f (C K 64825464) = 64825464 := map_ofNat (f.comp (C K)) _
  have e₃ : f (C K 2083136) = 2083136 := map_ofNat (f.comp (C K)) _
  have e₄ : f (C K 5277319168) = 5277319168 := map_ofNat (f.comp (C K)) _
  simp only [originalEquation_polynomial, literalOriginalY0Scalar, map_add, map_sub, map_mul,
    map_pow, e₁, e₂, e₃, e₄]

private theorem originalLinearU_polynomial :
    MvPolynomial.pderiv 0 (literalOriginalY0Equation K) =
      2*X K*(Y K)^4 - 5*C K 62742241*(X K)^4 +
        3*C K 64825464*(X K)^2*Y K - C K 2083136*(Y K)^2 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [originalEquation_polynomial, MvPolynomial.pderiv_X_of_ne h]; ring

private theorem originalLinearV_polynomial :
    MvPolynomial.pderiv 1 (literalOriginalY0Equation K) =
      4*(X K)^2*(Y K)^3 - 5*(Y K)^4 +
        C K 64825464*(X K)^3 - 2*C K 2083136*X K*Y K := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  simp [originalEquation_polynomial, MvPolynomial.pderiv_X_of_ne h]; ring

theorem literalOriginalY0LinearU_read (u v : K) :
    literalOriginalY0Gradient K u v 0 = literalOriginalY0LinearU u v := by
  let e := literalPlanePointEval K u v
  have eX : e (X K) = u := MvPolynomial.eval₂Hom_X' _ _ _
  have eY : e (Y K) = v := MvPolynomial.eval₂Hom_X' _ _ _
  have eC (c : K) : e (C K c) = c := MvPolynomial.eval₂Hom_C _ _ _
  change e (MvPolynomial.pderiv 0 (literalOriginalY0Equation K)) = _
  simp only [originalLinearU_polynomial, literalOriginalY0LinearU, map_add, map_sub,
    map_mul, map_pow, map_ofNat, eX, eY]

theorem literalOriginalY0LinearV_read (u v : K) :
    literalOriginalY0Gradient K u v 1 = literalOriginalY0LinearV u v := by
  let e := literalPlanePointEval K u v
  have eX : e (X K) = u := MvPolynomial.eval₂Hom_X' _ _ _
  have eY : e (Y K) = v := MvPolynomial.eval₂Hom_X' _ _ _
  have eC (c : K) : e (C K c) = c := MvPolynomial.eval₂Hom_C _ _ _
  change e (MvPolynomial.pderiv 1 (literalOriginalY0Equation K)) = _
  simp only [originalLinearV_polynomial, literalOriginalY0LinearV, map_add, map_sub,
    map_mul, map_pow, map_ofNat, eX, eY]

theorem literalOriginalY0Quad_discriminant_eq_actualHessian (u v : K) :
    (literalOriginalY0QuadUV u v)^2 -
        4*(literalOriginalY0QuadUU u v)*(literalOriginalY0QuadVV u v) =
      literalSexticActualHessianDiscriminant K u v :=
  (literalOriginalY0Quadratic_discriminant u v).trans
    (literalSexticActualHessianDiscriminant_formula K u v).symm

end EPIPaperISexticProj
