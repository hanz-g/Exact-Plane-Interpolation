import EPIPaperISexticOriginalImplicitEquation
import EPIPaperISexticOriginalHessianCleared
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Identify the displayed scalar Hessian with the actual second partials
of the dehomogenization F(1,u,v) of the original verified equation. -/
noncomputable section
namespace EPIPaperISexticProj
universe u
variable (K : Type u) [Field K]
private abbrev Aux := MvPolynomial (Fin 2) K
private abbrev x : Aux K := MvPolynomial.X 0
private abbrev y : Aux K := MvPolynomial.X 1
private abbrev C : K →+* Aux K := MvPolynomial.C

def literalSexticDehomCoords (i : Fin 3) : Aux K :=
  if i = 0 then 1 else if i = 1 then x K else y K

def literalSexticAffineEquation : Aux K :=
  MvPolynomial.eval₂Hom (C K) (literalSexticDehomCoords K) (literalSexticImplicitEquation K)

private theorem affineEquation_formula :
    literalSexticAffineEquation K =
      (x K)^2*(y K)^4 - C K 62742241*(x K)^5 - (y K)^5 +
        C K 64825464*(x K)^3*y K - C K 2083136*x K*(y K)^2 - C K 5277319168 := by
  have hF : literalSexticImplicitEquation K =
      (planeY K 1)^2*(planeY K 2)^4 - 62742241*(planeY K 0)*(planeY K 1)^5 -
        (planeY K 0)*(planeY K 2)^5 + 64825464*(planeY K 0)^2*(planeY K 1)^3*(planeY K 2) -
        2083136*(planeY K 0)^3*(planeY K 1)*(planeY K 2)^2 - 5277319168*(planeY K 0)^6 := rfl
  let e := MvPolynomial.eval₂Hom (C K) (literalSexticDehomCoords K)
  have e₀ : e (planeY K 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have e₁ : e (planeY K 1) = x K := MvPolynomial.eval₂Hom_X' _ _ _
  have e₂ : e (planeY K 2) = y K := MvPolynomial.eval₂Hom_X' _ _ _
  change e (literalSexticImplicitEquation K) = _
  simp only [hF, map_add, map_sub, map_mul, map_pow, map_ofNat, e₀, e₁, e₂,
    one_pow, one_mul, mul_one]

private theorem pderiv_ofNat_literal (i : Fin 2) (n : ℕ) [Nat.AtLeastTwo n] :
    MvPolynomial.pderiv i (OfNat.ofNat n : Aux K) = 0 := by
  rw [← map_ofNat (C K) n, MvPolynomial.pderiv_C]

private theorem pderiv_two_literal (i : Fin 2) :
    MvPolynomial.pderiv i (2 : Aux K) = 0 :=
  pderiv_ofNat_literal K i 2

private theorem pderiv_three_literal (i : Fin 2) :
    MvPolynomial.pderiv i (3 : Aux K) = 0 :=
  pderiv_ofNat_literal K i 3

private theorem pderiv_four_literal (i : Fin 2) :
    MvPolynomial.pderiv i (4 : Aux K) = 0 :=
  pderiv_ofNat_literal K i 4

private theorem pderiv_five_literal (i : Fin 2) :
    MvPolynomial.pderiv i (5 : Aux K) = 0 :=
  pderiv_ofNat_literal K i 5

attribute [local simp] pderiv_two_literal pderiv_three_literal pderiv_four_literal pderiv_five_literal

private theorem pderiv_affine_uu :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (literalSexticAffineEquation K)) =
      2*(y K)^4 - 20*C K 62742241*(x K)^3 + 6*C K 64825464*x K*y K := by
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp [affineEquation_formula, MvPolynomial.pderiv_X_of_ne hn]; ring

private theorem pderiv_affine_uv :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K)) =
      8*x K*(y K)^3 + 3*C K 64825464*(x K)^2 - 2*C K 2083136*y K := by
  have hn : (1 : Fin 2) ≠ 0 := by decide
  have hn' : (0 : Fin 2) ≠ 1 := by decide
  simp [affineEquation_formula, MvPolynomial.pderiv_X_of_ne hn,
    MvPolynomial.pderiv_X_of_ne hn']; ring

private theorem pderiv_affine_vv :
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K)) =
      12*(x K)^2*(y K)^2 - 20*(y K)^3 - 2*C K 2083136*x K := by
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp [affineEquation_formula, MvPolynomial.pderiv_X_of_ne hn]; ring

def literalSexticAffineEvaluation (u v : K) : Aux K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun i : Fin 2 => if i = 0 then u else v)

def literalSexticActualHessianDiscriminant (u v : K) : K :=
  let e := literalSexticAffineEvaluation K u v
  (e (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K))))^2 -
    (e (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (literalSexticAffineEquation K)))) *
    (e (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K))))

theorem literalSexticActualHessianDiscriminant_formula (u v : K) :
    literalSexticActualHessianDiscriminant K u v = literalSexticHessDiscriminant u v := by
  let e := literalSexticAffineEvaluation K u v
  have ex : e (x K) = u := MvPolynomial.eval₂Hom_X' _ _ _
  have ey : e (y K) = v := MvPolynomial.eval₂Hom_X' _ _ _
  change (e (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K))))^2 -
    (e (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (literalSexticAffineEquation K)))) *
    (e (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K)))) = _
  simp only [pderiv_affine_uv, pderiv_affine_uu, pderiv_affine_vv, map_add, map_sub,
    map_pow, map_mul, map_ofNat, ex, ey,
    literalSexticHessDiscriminant, literalSexticHessUV, literalSexticHessUU, literalSexticHessVV]

theorem literalSexticActualHessianDiscriminant_clear (a u v : K)
    (hu : u*a = a^5+1) (hv : v*a^2 = 89*a^5+1) :
    literalSexticActualHessianDiscriminant K u v * a^14 = literalSexticHessNumerator (a^5) := by
  rw [literalSexticActualHessianDiscriminant_formula, literalSexticHessDiscriminant_clear a u v hu hv]

end EPIPaperISexticProj
