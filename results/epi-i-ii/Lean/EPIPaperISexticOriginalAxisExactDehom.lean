import EPIPaperISexticOriginalImplicitEquation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The original sextic equation on the two literal charts Y₁=1 and
Y₂=1 at their coordinate origins. False is [0:1:0], true is [0:0:1].
In each case s=Y₀/Yᵢ, t=Yⱼ/Yᵢ for the other index j. -/
noncomputable section
namespace EPIPaperISexticProj

universe u
variable (K : Type u) [Field K]

def literalOriginalAxisDen : Bool → Fin 3
  | false => 1
  | true => 2

def literalOriginalAxisOther : Bool → Fin 3
  | false => 2
  | true => 1

def literalOriginalAxisCoordinates (b : Bool) (j : Fin 3) : MvPolynomial (Fin 2) K :=
  if j = literalOriginalAxisDen b then 1 else
    if j = 0 then MvPolynomial.X (0 : Fin 2) else MvPolynomial.X (1 : Fin 2)

def literalOriginalAxisDehom (b : Bool) : SexticPlanePoly K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (literalOriginalAxisCoordinates K b)

theorem literalOriginalAxisDehom_den (b : Bool) :
    literalOriginalAxisDehom K b (planeY K (literalOriginalAxisDen b)) = 1 := by
  change MvPolynomial.aeval (literalOriginalAxisCoordinates K b)
    (MvPolynomial.X (literalOriginalAxisDen b)) = _
  simp only [MvPolynomial.aeval_X, literalOriginalAxisCoordinates, ite_true]

theorem literalOriginalAxisDehom_Y0 (b : Bool) :
    literalOriginalAxisDehom K b (planeY K 0) = MvPolynomial.X (0 : Fin 2) := by
  change MvPolynomial.aeval (literalOriginalAxisCoordinates K b) (MvPolynomial.X 0) = _
  rw [MvPolynomial.aeval_X]
  cases b <;> rfl

theorem literalOriginalAxisDehom_other (b : Bool) :
    literalOriginalAxisDehom K b (planeY K (literalOriginalAxisOther b)) = MvPolynomial.X (1 : Fin 2) := by
  change MvPolynomial.aeval (literalOriginalAxisCoordinates K b)
    (MvPolynomial.X (literalOriginalAxisOther b)) = _
  rw [MvPolynomial.aeval_X]
  cases b <;> rfl

def literalOriginalAxisEquation (b : Bool) : MvPolynomial (Fin 2) K :=
  literalOriginalAxisDehom K b (literalSexticImplicitEquation K)

private abbrev s : MvPolynomial (Fin 2) K := MvPolynomial.X 0
private abbrev t : MvPolynomial (Fin 2) K := MvPolynomial.X 1
private abbrev C : K →+* MvPolynomial (Fin 2) K := MvPolynomial.C

private theorem literalSexticEquation_native :
    literalSexticImplicitEquation K =
      (planeY K 1)^2*(planeY K 2)^4 - 62742241*(planeY K 0)*(planeY K 1)^5 -
        (planeY K 0)*(planeY K 2)^5 + 64825464*(planeY K 0)^2*(planeY K 1)^3*(planeY K 2) -
        2083136*(planeY K 0)^3*(planeY K 1)*(planeY K 2)^2 - 5277319168*(planeY K 0)^6 := rfl

theorem literalOriginalAxisEquation_B :
    literalOriginalAxisEquation K false =
      (t K)^4 - C K 62742241*s K - s K*(t K)^5 +
        C K 64825464*(s K)^2*t K - C K 2083136*(s K)^3*(t K)^2 -
        C K 5277319168*(s K)^6 := by
  let e := literalOriginalAxisDehom K false
  have h0 : e (planeY K 0) = s K := literalOriginalAxisDehom_Y0 K false
  have h1 : e (planeY K 1) = 1 := literalOriginalAxisDehom_den K false
  have h2 : e (planeY K 2) = t K := literalOriginalAxisDehom_other K false
  change e (literalSexticImplicitEquation K) = _
  simp only [literalSexticEquation_native, map_mul, map_add, map_sub, map_pow, map_ofNat,
    h0, h1, h2, one_pow, one_mul, mul_one]

theorem literalOriginalAxisEquation_C :
    literalOriginalAxisEquation K true =
      (t K)^2 - C K 62742241*s K*(t K)^5 - s K +
        C K 64825464*(s K)^2*(t K)^3 - C K 2083136*(s K)^3*t K -
        C K 5277319168*(s K)^6 := by
  let e := literalOriginalAxisDehom K true
  have h0 : e (planeY K 0) = s K := literalOriginalAxisDehom_Y0 K true
  have h1 : e (planeY K 1) = t K := literalOriginalAxisDehom_other K true
  have h2 : e (planeY K 2) = 1 := literalOriginalAxisDehom_den K true
  change e (literalSexticImplicitEquation K) = _
  simp only [literalSexticEquation_native, map_mul, map_add, map_sub, map_pow, map_ofNat,
    h0, h1, h2, one_pow, mul_one]

def literalOriginalAxisOrigin : MvPolynomial (Fin 2) K →+* K := MvPolynomial.constantCoeff

theorem literalOriginalAxisOrigin_onEquation (b : Bool) :
    literalOriginalAxisOrigin K (literalOriginalAxisEquation K b) = 0 := by
  cases b
  · rw [literalOriginalAxisEquation_B]
    simp [literalOriginalAxisOrigin]
  · rw [literalOriginalAxisEquation_C]
    simp [literalOriginalAxisOrigin]

theorem literalOriginalAxisOrigin_linear_B :
    literalOriginalAxisOrigin K (MvPolynomial.pderiv 0 (literalOriginalAxisEquation K false)) =
      -(62742241 : K) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [literalOriginalAxisEquation_B, literalOriginalAxisOrigin, MvPolynomial.pderiv_X_of_ne h]

theorem literalOriginalAxisOrigin_linear_C :
    literalOriginalAxisOrigin K (MvPolynomial.pderiv 0 (literalOriginalAxisEquation K true)) =
      -(1 : K) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [literalOriginalAxisEquation_C, literalOriginalAxisOrigin, MvPolynomial.pderiv_X_of_ne h]

theorem literalOriginalAxisOrigin_linear_ne_zero [CharZero K] (b : Bool) :
    literalOriginalAxisOrigin K (MvPolynomial.pderiv 0 (literalOriginalAxisEquation K b)) ≠ 0 := by
  cases b
  · rw [literalOriginalAxisOrigin_linear_B]
    norm_num
  · rw [literalOriginalAxisOrigin_linear_C]
    exact neg_ne_zero.mpr one_ne_zero

def literalOriginalSexticRestrictY0 :
    SexticPlanePoly K →+* SexticPlanePoly K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j : Fin 3 =>
    if j = 0 then 0 else MvPolynomial.X j)

theorem literalOriginalSexticRestrictY0_equation :
    literalOriginalSexticRestrictY0 K (literalSexticImplicitEquation K) =
      (planeY K 1)^2*(planeY K 2)^4 := by
  let e := literalOriginalSexticRestrictY0 K
  have h0 : e (planeY K 0) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have h1 : e (planeY K 1) = planeY K 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have h2 : e (planeY K 2) = planeY K 2 := MvPolynomial.eval₂Hom_X' _ _ _
  change e (literalSexticImplicitEquation K) = _
  rw [literalSexticEquation_native]
  simp [h0, h1, h2]

end EPIPaperISexticProj
