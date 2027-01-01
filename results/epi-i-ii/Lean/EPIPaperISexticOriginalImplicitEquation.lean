import EPIPaperISexticOriginalProjectiveIdeal
import Mathlib.Tactic.Ring

/-! The explicit characteristic-zero equation of the original sextic
vanishes identically under the original substitution, in fact over any
field. This module does not identify the entire homogeneous kernel. -/
noncomputable section

namespace EPIPaperISexticProj
universe u

private def implicitExpression {R : Type u} [CommRing R] (y s t : R) : R :=
  s^2 * t^4 - 62742241*y*s^5 - y*t^5 + 64825464*y^2*s^3*t -
    2083136*y^3*s*t^2 - 5277319168*y^6

private theorem map_implicitExpression {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (y s t : R) :
    f (implicitExpression y s t) = implicitExpression (f y) (f s) (f t) := by
  simp only [implicitExpression, map_mul, map_pow, map_ofNat, map_sub, map_add]

private def compressed {R : Type u} [CommRing R] (a b : R) : R :=
  (a+b)^2*(89*a+b)^4 - 62742241*a*(a+b)^5 - b*(89*a+b)^5 +
    64825464*a*b*(a+b)^3*(89*a+b) - 2083136*a*b^2*(a+b)*(89*a+b)^2 -
    5277319168*a^2*b^4

private theorem compressed_zero {R : Type u} [CommRing R] (a b : R) :
    compressed a b = 0 := by
  unfold compressed
  ring

private theorem implicitExpression_factor {R : Type u} [CommRing R] (x z : R) :
    implicitExpression (x^2*z^4) (x*(x^5+z^5)) (z*(89*x^5+z^5)) =
      (x^2*z^4) * compressed (x^5) (z^5) := by
  unfold implicitExpression compressed
  ring

variable (K : Type u) [Field K]

def literalSexticImplicitEquation : SexticPlanePoly K :=
  implicitExpression (planeY K 0) (planeY K 1) (planeY K 2)

theorem literalSexticImplicitEquation_substitution :
    literalSexticSubstitution K (literalSexticImplicitEquation K) = 0 := by
  unfold literalSexticImplicitEquation
  rw [map_implicitExpression, literalSexticSubstitution_Y K 0,
    literalSexticSubstitution_Y K 1, literalSexticSubstitution_Y K 2,
    forms_0, forms_1, forms_2]
  let x := coordX K
  let z := coordZ K
  have hB : formB K = x*(x^5+z^5) := by
    change x^6+x*z^5 = _
    ring
  have h89 : MvPolynomial.C (89 : K) = (89 : Poly K) :=
    map_ofNat (MvPolynomial.C : K →+* Poly K) 89
  have hC : formC K = z*(89*x^5+z^5) := by
    change MvPolynomial.C (89 : K) * (x^5*z) + z^6 = _
    rw [h89]
    ring
  rw [hB, hC]
  change implicitExpression (x^2*z^4) (x*(x^5+z^5)) (z*(89*x^5+z^5)) = 0
  rw [implicitExpression_factor, compressed_zero, mul_zero]

theorem literalSexticImplicitEquation_mem :
    literalSexticImplicitEquation K ∈ literalSexticProjectiveIdeal K :=
  literalSexticImplicitEquation_substitution K

theorem literalSexticImplicitEquation_ne_zero : literalSexticImplicitEquation K ≠ 0 := by
  let e : SexticPlanePoly K →+* K :=
    MvPolynomial.eval₂Hom (RingHom.id K) (fun i => if i = (0 : Fin 3) then 0 else 1)
  have h (i : Fin 3) : e (planeY K i) = if i = 0 then 0 else 1 :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have he : e (literalSexticImplicitEquation K) = 1 := by
    rw [literalSexticImplicitEquation, map_implicitExpression, h 0, h 1, h 2,
      ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]
    simp [implicitExpression]
  intro hz
  exact one_ne_zero (he.symm.trans ((congrArg e hz).trans (map_zero e)))

theorem literalSexticImplicitEquation_homogeneous :
    MvPolynomial.IsHomogeneous (literalSexticImplicitEquation K) 6 := by
  let y := planeY K 0
  let s := planeY K 1
  let t := planeY K 2
  have hy : MvPolynomial.IsHomogeneous y 1 := planeY_grade K 0
  have hs : MvPolynomial.IsHomogeneous s 1 := planeY_grade K 1
  have ht : MvPolynomial.IsHomogeneous t 1 := planeY_grade K 2
  have hC (a : K) : MvPolynomial.IsHomogeneous (MvPolynomial.C a : SexticPlanePoly K) 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3) a
  have h0 : MvPolynomial.IsHomogeneous (s^2*t^4) 6 := (hs.pow 2).mul (ht.pow 4)
  have h1 : MvPolynomial.IsHomogeneous (62742241*y*s^5) 6 := by
    simpa only [map_ofNat] using (((hC 62742241).mul hy).mul (hs.pow 5))
  have h2 : MvPolynomial.IsHomogeneous (y*t^5) 6 := hy.mul (ht.pow 5)
  have h3 : MvPolynomial.IsHomogeneous (64825464*y^2*s^3*t) 6 := by
    simpa only [map_ofNat] using ((((hC 64825464).mul (hy.pow 2)).mul (hs.pow 3)).mul ht)
  have h4 : MvPolynomial.IsHomogeneous (2083136*y^3*s*t^2) 6 := by
    simpa only [map_ofNat] using ((((hC 2083136).mul (hy.pow 3)).mul hs).mul (ht.pow 2))
  have h5 : MvPolynomial.IsHomogeneous (5277319168*y^6) 6 := by
    simpa only [map_ofNat] using ((hC 5277319168).mul (hy.pow 6))
  exact ((((h0.sub h1).sub h2).add h3).sub h4).sub h5

theorem literalSexticImplicitEquation_totalDegree :
    (literalSexticImplicitEquation K).totalDegree = 6 :=
  (literalSexticImplicitEquation_homogeneous K).totalDegree
    (literalSexticImplicitEquation_ne_zero K)

end EPIPaperISexticProj
