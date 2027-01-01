import EPIPaperISexticOriginalAffineEquationVanishing
import EPIPaperISexticOriginalFirstTaylor
import EPIPaperISexticActualAffineImageE0CotangentMap
import EPIPaperISexticActualE0FiveLiftRoster

/-! The original implicit affine equation has zero gradient at the common
center of the two actual transverse original image jets. No Hessian,
node, or comparison with a formal local completion is assumed. -/
noncomputable section

namespace EPIPaperISexticProj
universe u
variable (K : Type u) [Field K]

def literalOriginalE0CenterCoord (a : K) (ha : IsUnit a) (j : Fin 2) : K :=
  actualAffineImageParamRead K a ha (actualAffineImageJetCoord K j)

def literalOriginalY0Gradient (u v : K) (j : Fin 2) : K :=
  literalPlanePointEval K u v (MvPolynomial.pderiv j (literalOriginalY0Equation K))

private theorem sameActualJetOnPlane (a : K) (ha : IsUnit a) :
    literalPlaneDualEval K (literalOriginalE0CenterCoord K a ha 0)
      (literalOriginalE0CenterCoord K a ha 1) (actualAffineImageJetCoefficient K a ha 0)
      (actualAffineImageJetCoefficient K a ha 1) =
      (actualAffineImageParamJet K a ha).comp (Ideal.Quotient.mk (affineImageIdeal K)) := by
  let E := literalPlaneDualEval K (literalOriginalE0CenterCoord K a ha 0)
    (literalOriginalE0CenterCoord K a ha 1) (actualAffineImageJetCoefficient K a ha 0)
    (actualAffineImageJetCoefficient K a ha 1)
  let jet := actualAffineImageParamJet K a ha
  have hcoord (j : Fin 2) :
      jet (actualAffineImageJetCoord K j) =
        (literalOriginalE0CenterCoord K a ha j, actualAffineImageJetCoefficient K a ha j) := by
    apply TrivSqZeroExt.ext
    · exact RingHom.congr_fun (actualAffineImageParamJet_reduce K a ha) (actualAffineImageJetCoord K j)
    · rfl
  change E = jet.comp (Ideal.Quotient.mk (affineImageIdeal K))
  apply MvPolynomial.ringHom_ext
  · intro c
    change E (MvPolynomial.C c) = jet (algebraMap K (AffineImageRing K) c)
    rw [actualAffineImageParamJet_scalar K a ha c]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro j
    change E (MvPolynomial.X j) = jet (actualAffineImageJetCoord K j)
    rcases ((show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j) with rfl | rfl
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hcoord 0).symm
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hcoord 1).symm

theorem literalOriginalY0Gradient_onActualJet (a : K) (ha : IsUnit a) :
    literalOriginalY0Gradient K (literalOriginalE0CenterCoord K a ha 0)
          (literalOriginalE0CenterCoord K a ha 1) 0 * actualAffineImageJetCoefficient K a ha 0 +
      literalOriginalY0Gradient K (literalOriginalE0CenterCoord K a ha 0)
          (literalOriginalE0CenterCoord K a ha 1) 1 * actualAffineImageJetCoefficient K a ha 1 = 0 := by
  let u := literalOriginalE0CenterCoord K a ha 0
  let v := literalOriginalE0CenterCoord K a ha 1
  let du := actualAffineImageJetCoefficient K a ha 0
  let dv := actualAffineImageJetCoefficient K a ha 1
  have hz : literalPlaneDualEval K u v du dv (literalOriginalY0Equation K) = 0 := by
    change literalPlaneDualEval K (literalOriginalE0CenterCoord K a ha 0)
      (literalOriginalE0CenterCoord K a ha 1) (actualAffineImageJetCoefficient K a ha 0)
      (actualAffineImageJetCoefficient K a ha 1) (literalOriginalY0Equation K) = 0
    rw [sameActualJetOnPlane K a ha, RingHom.comp_apply, literalOriginalY0Equation_class_zero, map_zero]
  exact (literalPlaneDualEval_snd K (literalOriginalY0Equation K) u v du dv).symm.trans
    (congrArg (fun z : TrivSqZeroExt K K => z.snd) hz)

theorem literalOriginalY0Gradient_zero_of_matchedPair (a b : K) (ha : IsUnit a) (hb : IsUnit b)
    (hmatch : actualAffineImageParamRead K a ha = actualAffineImageParamRead K b hb)
    (hdet : actualAffineImageJetCoefficient K a ha 0 * actualAffineImageJetCoefficient K b hb 1 -
      actualAffineImageJetCoefficient K b hb 0 * actualAffineImageJetCoefficient K a ha 1 ≠ 0) :
    literalOriginalY0Gradient K (literalOriginalE0CenterCoord K a ha 0)
      (literalOriginalE0CenterCoord K a ha 1) 0 = 0 ∧
    literalOriginalY0Gradient K (literalOriginalE0CenterCoord K a ha 0)
      (literalOriginalE0CenterCoord K a ha 1) 1 = 0 := by
  let u := literalOriginalE0CenterCoord K a ha 0
  let v := literalOriginalE0CenterCoord K a ha 1
  let x := literalOriginalY0Gradient K u v 0
  let y := literalOriginalY0Gradient K u v 1
  let a₀ := actualAffineImageJetCoefficient K a ha 0
  let a₁ := actualAffineImageJetCoefficient K a ha 1
  let b₀ := actualAffineImageJetCoefficient K b hb 0
  let b₁ := actualAffineImageJetCoefficient K b hb 1
  have h0 : literalOriginalE0CenterCoord K b hb 0 = u :=
    (RingHom.congr_fun hmatch (actualAffineImageJetCoord K 0)).symm
  have h1 : literalOriginalE0CenterCoord K b hb 1 = v :=
    (RingHom.congr_fun hmatch (actualAffineImageJetCoord K 1)).symm
  have hl : x*a₀+y*a₁ = 0 := literalOriginalY0Gradient_onActualJet K a ha
  have hr : x*b₀+y*b₁ = 0 := by
    have hr := literalOriginalY0Gradient_onActualJet K b hb
    rw [h0,h1] at hr
    exact hr
  have ex : x*(a₀*b₁-b₀*a₁) = 0 := by
    calc
      _ = (x*a₀+y*a₁)*b₁ - (x*b₀+y*b₁)*a₁ := by ring
      _ = 0 := by simp [hl,hr]
  have ey : y*(a₀*b₁-b₀*a₁) = 0 := by
    calc
      _ = (x*b₀+y*b₁)*a₀ - (x*a₀+y*a₁)*b₀ := by ring
      _ = 0 := by simp [hl,hr]
  exact ⟨(mul_eq_zero.mp ex).resolve_right hdet, (mul_eq_zero.mp ey).resolve_right hdet⟩

variable {R : Type*} [CommRing R] {red : R →+* PaperIFiveSextic.F}
variable (d : ActualE0FiveLiftRoster R red)
variable (inc : R →+* K) (hinj : Function.Injective inc)

theorem literalOriginalY0Gradient_zero_atRoster [CharZero K] (i : ActualE0PairIndex) :
    let a := inc (d.left i)
    let ua := d.left_unit inc hinj i
    let u := literalOriginalE0CenterCoord K a ua 0
    let v := literalOriginalE0CenterCoord K a ua 1
    literalOriginalY0Gradient K u v 0 = 0 ∧ literalOriginalY0Gradient K u v 1 = 0 :=
  literalOriginalY0Gradient_zero_of_matchedPair K (inc (d.left i)) (inc (d.right i))
    (d.left_unit inc hinj i) (d.right_unit inc hinj i)
    (d.pair_affineImageRead_eq inc hinj i) (d.pair_tangent_det_nonzero inc hinj i)

end EPIPaperISexticProj
