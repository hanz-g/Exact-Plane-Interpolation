import EPIPaperISexticOriginalCobleReesCenterTaylorData
import EPIPaperISexticOriginalCubicFactorAlgebra
import EPICobleActualNativeReesPolynomialEquiv

/-! Specialize the generic Taylor factor through the strict actual
polynomial equivalence on each original native Rees chart. The resulting
equations are on the starting chart, not on a substituted polynomial model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIOneMarkedRees EPIOneMarkedRees.Overlap EPIOneMarkedRees.IdealSections.Principal
open EPIOneMarkedRees.NativePolynomial OriginalCubicFactorAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X₀ : R K := MvPolynomial.X (0 : Fin 2)
private abbrev X₁ : R K := MvPolynomial.X (1 : Fin 2)

private theorem markedNativeFactorThroughPolynomial (k : Fin 10) (i : Fin 2)
    (a b : NativeChart (originalCobleReesCenter K k) i)
    (ha : let p := originalCobleReesCenter K k
      let e := nativePolynomialEquiv p i
      e (nativeCoeff p i (MvPolynomial.X (0 : Fin 2))) = MvPolynomial.C p.1 + X₀ K * e a)
    (hb : let p := originalCobleReesCenter K k
      let e := nativePolynomialEquiv p i
      e (nativeCoeff p i (MvPolynomial.X (1 : Fin 2))) = MvPolynomial.C p.2 + X₀ K * e b) :
    let p := originalCobleReesCenter K k
    let φ := nativeCoeff p i
    let c : K →+* NativeChart p i := φ.comp MvPolynomial.C
    let t := φ (markedGenerator p i)
    ∃ w : NativeChart p i, φ (literalOriginalY0Equation K) =
      t^2 * (literalOriginalY0Quadratic (c p.1) (c p.2) a b + t*w) := by
  let p := originalCobleReesCenter K k
  let φ := nativeCoeff p i
  let c : K →+* NativeChart p i := φ.comp MvPolynomial.C
  let t := φ (markedGenerator p i)
  let e := nativePolynomialEquiv p i
  let ψ : R K →+* R K := e.toRingHom.comp φ
  let F := φ (literalOriginalY0Equation K)
  have hF : e F = literalOriginalY0Scalar
      (e (φ (MvPolynomial.X (0 : Fin 2)))) (e (φ (MvPolynomial.X (1 : Fin 2)))) :=
    literalOriginalY0Equation_map K ψ
  have h0 := low_coefficients_zero_map (MvPolynomial.C : K →+* R K) p.1 p.2
    (originalCobleReesCenter_taylor_data K k)
  obtain ⟨w,hw⟩ := translated_sextic_factor
    (MvPolynomial.C p.1) (MvPolynomial.C p.2) (X₀ K) (e a) (e b) h0
  have hrad : e t = X₀ K := nativePolynomialEquiv_radius p i
  have hC₀ : e (c p.1) = MvPolynomial.C p.1 := chartToPolynomial_constant p i p.1
  have hC₁ : e (c p.2) = MvPolynomial.C p.2 := chartToPolynomial_constant p i p.2
  have hActual : e F = (e t)^2 *
      (literalOriginalY0Quadratic (e (c p.1)) (e (c p.2)) (e a) (e b) + e t*w) := by
    calc
      e F = literalOriginalY0Scalar (e (φ (MvPolynomial.X (0 : Fin 2))))
          (e (φ (MvPolynomial.X (1 : Fin 2)))) := hF
      _ = literalOriginalY0Scalar (MvPolynomial.C p.1 + X₀ K*e a)
          (MvPolynomial.C p.2 + X₀ K*e b) := congrArg₂ literalOriginalY0Scalar ha hb
      _ = (X₀ K)^2 * (literalOriginalY0Quadratic (MvPolynomial.C p.1)
          (MvPolynomial.C p.2) (e a) (e b) + X₀ K*w) := hw
      _ = _ := by rw [hrad,hC₀,hC₁]
  let wNative : NativeChart p i := e.symm w
  have hBack :
      e F = (e t)^2 *
          (literalOriginalY0Quadratic (e (c p.1)) (e (c p.2)) (e a) (e b) + e t*w) →
        F = t^2 * (literalOriginalY0Quadratic (c p.1) (c p.2) a b + t*wNative) :=
    @factor_across_equiv (NativeChart p i) (R K)
      (inferInstance : CommRing (NativeChart p i)) (inferInstance : CommRing (R K))
      e F t (c p.1) (c p.2) a b w
  have hNative : F = t^2 * (literalOriginalY0Quadratic (c p.1) (c p.2) a b + t*wNative) :=
    hBack hActual
  exact ⟨wNative, hNative⟩

theorem originalCobleNativeLeftSexticFactor (k : Fin 10) :
    let p := originalCobleReesCenter K k
    let ψ := nativeCoeff p 0
    let c : K →+* NativeChart p 0 := ψ.comp MvPolynomial.C
    let t := ψ (markedGenerator p 0)
    ∃ w : NativeChart p 0, ψ (literalOriginalY0Equation K) =
      t^2 * (literalOriginalY0Quadratic (c p.1) (c p.2) 1 (leftRatio p) + t*w) := by
  let p := originalCobleReesCenter K k
  let e := nativePolynomialEquiv p 0
  have hOne : e (1 : NativeChart p 0) = (1 : R K) := map_one e
  have hRatio : e (leftRatio p) = X₁ K := chartToPolynomial_leftRatio p
  have hx : e (nativeCoeff p 0 (MvPolynomial.X (0 : Fin 2))) =
      MvPolynomial.C p.1 + X₀ K*e (1 : NativeChart p 0) := by
    rw [hOne,mul_one]
    exact (chartToPolynomial_variable p 0 0).trans
      (congrArg (fun z : R K => MvPolynomial.C p.1+z) (ite_eq_left rfl))
  have hy : e (nativeCoeff p 0 (MvPolynomial.X (1 : Fin 2))) =
      MvPolynomial.C p.2 + X₀ K*e (leftRatio p) := by
    rw [hRatio]
    exact (chartToPolynomial_variable p 0 1).trans
      (congrArg (fun z : R K => MvPolynomial.C p.2+z) (ite_eq_right (by decide : (1 : Fin 2) ≠ 0)))
  exact markedNativeFactorThroughPolynomial K k 0 1 (leftRatio p) hx hy

theorem originalCobleNativeRightSexticFactor (k : Fin 10) :
    let p := originalCobleReesCenter K k
    let ψ := nativeCoeff p 1
    let c : K →+* NativeChart p 1 := ψ.comp MvPolynomial.C
    let t := ψ (markedGenerator p 1)
    ∃ w : NativeChart p 1, ψ (literalOriginalY0Equation K) =
      t^2 * (literalOriginalY0Quadratic (c p.1) (c p.2) (rightRatio p) 1 + t*w) := by
  let p := originalCobleReesCenter K k
  let e := nativePolynomialEquiv p 1
  have hOne : e (1 : NativeChart p 1) = (1 : R K) := map_one e
  have hRatio : e (rightRatio p) = X₁ K := chartToPolynomial_rightRatio p
  have hx : e (nativeCoeff p 1 (MvPolynomial.X (0 : Fin 2))) =
      MvPolynomial.C p.1 + X₀ K*e (rightRatio p) := by
    rw [hRatio]
    exact (chartToPolynomial_variable p 1 0).trans
      (congrArg (fun z : R K => MvPolynomial.C p.1+z) (ite_eq_right (by decide : (0 : Fin 2) ≠ 1)))
  have hy : e (nativeCoeff p 1 (MvPolynomial.X (1 : Fin 2))) =
      MvPolynomial.C p.2 + X₀ K*e (1 : NativeChart p 1) := by
    rw [hOne,mul_one]
    exact (chartToPolynomial_variable p 1 1).trans
      (congrArg (fun z : R K => MvPolynomial.C p.2+z) (ite_eq_left rfl))
  exact markedNativeFactorThroughPolynomial K k 1 (rightRatio p) 1 hx hy

end EPIPaperISexticProj.E0AlgebraicSpecialization
