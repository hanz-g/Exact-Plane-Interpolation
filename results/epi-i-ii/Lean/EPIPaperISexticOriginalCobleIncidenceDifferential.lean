import EPIPaperISexticOriginalCobleIncidenceValueRows
import EPIPaperISexticOriginalE0MarkedHessianSpecialization

/-! The actual linearized value/gradient rows at the original §13.6 ordered marks. The value
coordinates use the same homogeneous representatives as the value leaf; the gradient coordinates
use the actual plane X₀ frame. A change of value frame only rescales each row by a unit.
Surjectivity is not the normal-obstruction identification. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleIncidenceAffineEval (i : ActualE0PairIndex) :
    MvPolynomial (Fin 2) K →+* K :=
  literalSexticAffineEvaluation K
    (originalY0MarkedAffineRead K i (actualAffineImageJetCoord K 0))
    (originalY0MarkedAffineRead K i (actualAffineImageJetCoord K 1))

def originalCobleIncidenceGradient (F : ↥(planeGrade K 6)) (i : ActualE0PairIndex) : K × K :=
  let G := MvPolynomial.eval₂Hom MvPolynomial.C (literalSexticDehomCoords K) F.1
  let e := originalCobleIncidenceAffineEval K i
  (e (MvPolynomial.pderiv 0 G), e (MvPolynomial.pderiv 1 G))

private abbrev hUU (i : ActualE0PairIndex) : K :=
  originalCobleIncidenceAffineEval K i
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (literalSexticAffineEquation K)))

private abbrev hUV (i : ActualE0PairIndex) : K :=
  originalCobleIncidenceAffineEval K i
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K)))

private abbrev hVV (i : ActualE0PairIndex) : K :=
  originalCobleIncidenceAffineEval K i
    (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K)))

def originalCobleIncidenceHessian (i : ActualE0PairIndex) (v : K × K) : K × K :=
  (hUU K i * v.1 + hUV K i * v.2, hUV K i * v.1 + hVV K i * v.2)

theorem originalCobleIncidenceHessian_mixed_read (i : ActualE0PairIndex) (v : K × K) :
    (originalCobleIncidenceHessian K i v).2 =
      originalCobleIncidenceAffineEval K i
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 (literalSexticAffineEquation K))) * v.1 +
        originalCobleIncidenceAffineEval K i
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (literalSexticAffineEquation K))) * v.2 := by
  have he := MvPolynomial.pderiv_comm (0 : Fin 2) (1 : Fin 2) (literalSexticAffineEquation K)
  exact congrArg (fun F : MvPolynomial (Fin 2) K =>
    originalCobleIncidenceAffineEval K i F * v.1 + hVV K i * v.2) he

theorem originalCobleIncidenceHessian_surjective (i : ActualE0PairIndex) :
    Function.Surjective (originalCobleIncidenceHessian K i) := by
  let a : K := hUU K i
  let b : K := hUV K i
  let c : K := hVV K i
  let Δ := a*c - b*b
  have hc : b^2-a*c ≠ 0 := originalY0MarkedHessianDiscriminant_ne_zero K i
  have hΔ : Δ ≠ 0 := by
    intro hz
    apply hc
    have hh : b^2-a*c = -Δ := by dsimp only [Δ]; ring
    rw [hh,hz,neg_zero]
  intro w
  let A := c*w.1 - b*w.2
  let B := a*w.2 - b*w.1
  refine ⟨(Δ⁻¹*A, Δ⁻¹*B), Prod.ext ?_ ?_⟩
  · change a*(Δ⁻¹*A) + b*(Δ⁻¹*B) = w.1
    have h : a*(Δ⁻¹*A) + b*(Δ⁻¹*B) = w.1*(Δ*Δ⁻¹) := by
      dsimp only [A,B,Δ]
      ring
    exact h.trans (by rw [mul_inv_cancel₀ hΔ,mul_one])
  · change b*(Δ⁻¹*A) + c*(Δ⁻¹*B) = w.2
    have h : b*(Δ⁻¹*A) + c*(Δ⁻¹*B) = w.2*(Δ*Δ⁻¹) := by
      dsimp only [A,B,Δ]
      ring
    exact h.trans (by rw [mul_inv_cancel₀ hΔ,mul_one])

def originalCobleIncidenceDifferential
    (F : ↥(planeGrade K 6)) (v : ActualE0PairIndex → K × K) :
    (ActualE0PairIndex → K) × (ActualE0PairIndex → K × K) :=
  (originalCobleIncidenceValueRows K F,
    fun i =>
      ((originalCobleIncidenceGradient K F i).1 + (originalCobleIncidenceHessian K i (v i)).1,
        (originalCobleIncidenceGradient K F i).2 + (originalCobleIncidenceHessian K i (v i)).2))

theorem originalCobleIncidenceDifferential_surjective :
    Function.Surjective (fun p : ↥(planeGrade K 6) × (ActualE0PairIndex → K × K) =>
      originalCobleIncidenceDifferential K p.1 p.2) := by
  intro w
  obtain ⟨F,hF⟩ := originalCobleIncidenceValueRows_surjective K w.1
  let r (i : ActualE0PairIndex) : K × K :=
    ((w.2 i).1 - (originalCobleIncidenceGradient K F i).1,
      (w.2 i).2 - (originalCobleIncidenceGradient K F i).2)
  have hR (i : ActualE0PairIndex) := originalCobleIncidenceHessian_surjective K i (r i)
  let v (i : ActualE0PairIndex) := Classical.choose (hR i)
  have hv (i : ActualE0PairIndex) : originalCobleIncidenceHessian K i (v i) = r i :=
    Classical.choose_spec (hR i)
  refine ⟨(F,v), Prod.ext hF ?_⟩
  funext i
  change ((originalCobleIncidenceGradient K F i).1 + (originalCobleIncidenceHessian K i (v i)).1,
     (originalCobleIncidenceGradient K F i).2 + (originalCobleIncidenceHessian K i (v i)).2) = w.2 i
  rw [hv i]
  exact Prod.ext (by dsimp only [r]; ring) (by dsimp only [r]; ring)

end EPIPaperISexticProj.E0AlgebraicSpecialization
