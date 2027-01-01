import BiranIIActualDNCLandedPullback
import BiranIIActualReesProjection
import Mathlib.Algebra.MvPolynomial.Monad

/-! An actual local scheme section for a specified marking, obtained from the
original Rees τ chart. No assertion identifies this affine construction with a
separately constructed global section after descent or gluing. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (q : Fin 2 → R)

def firstDNCActualTauChartι :
    Spec (.of (firstDNCActualTauChart τ hτ)) ⟶ Proj (ReesG (firstDNCOriginalCenter τ)) :=
  Proj.awayι (ReesG (firstDNCOriginalCenter τ))
    (actualReesMonomial (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ))
    (reesAlgebra.monomialDegreeOne_mem_grade (firstDNCTauIndex τ hτ).property.1)
    (by decide : 0 < 1)

omit [IsDomain R] in
instance firstDNCActualTauChartι_isOpenImmersion :
    IsOpenImmersion (firstDNCActualTauChartι τ hτ) :=
  inferInstanceAs (IsOpenImmersion
    (Proj.awayι (ReesG (firstDNCOriginalCenter τ))
      (actualReesMonomial (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ))
      (reesAlgebra.monomialDegreeOne_mem_grade (firstDNCTauIndex τ hτ).property.1)
      (by decide : 0 < 1)))

omit [IsDomain R] in
theorem firstDNCActualTauChartι_opensRange :
    (firstDNCActualTauChartι τ hτ).opensRange =
      Proj.basicOpen (ReesG (firstDNCOriginalCenter τ))
        (actualReesMonomial (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)) :=
  Proj.opensRange_awayι _ _ _ _

def firstDNCMarkedSectionOnTauChart :
    Spec (.of R) ⟶ Spec (.of (firstDNCActualTauChart τ hτ)) :=
  Spec.map (CommRingCat.ofHom (firstDNCMarkedTauChartEval τ hτ q))

def firstDNCMarkedSectionInFirstBlowup :
    Spec (.of R) ⟶ Proj (ReesG (firstDNCOriginalCenter τ)) :=
  firstDNCMarkedSectionOnTauChart τ hτ q ≫ firstDNCActualTauChartι τ hτ

theorem firstDNCMarkedSection_factorsThroughTauChart :
    firstDNCMarkedSectionInFirstBlowup τ hτ q =
      Spec.map (CommRingCat.ofHom (firstDNCMarkedTauChartEval τ hτ q)) ≫
        firstDNCActualTauChartι τ hτ := rfl

theorem firstDNCMarkedTauChartEval_comp_originalBase :
    (firstDNCMarkedTauChartEval τ hτ q).comp
      (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)) =
        eval₂Hom (RingHom.id R) (fun i => τ * q i) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change firstDNCMarkedTauChartEval τ hτ q
      ((algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)) (C r)) = _
    exact (firstDNCMarkedTauChartEval_coeff τ hτ q r).trans
      (eval₂Hom_C (RingHom.id R) (fun i : Fin 2 => τ * q i) r).symm
  · intro i
    change firstDNCMarkedTauChartEval τ hτ q
      ((algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)) (X i)) = _
    rw [← firstDNCActualPolyToChart_X_scaled, map_mul, firstDNCActualPolyToChart_C,
      firstDNCActualPolyToChart_X, map_mul, firstDNCMarkedTauChartEval_coeff,
      firstDNCMarkedTauChartEval_ratio, eval₂Hom_X']

theorem firstDNCMarkedSection_comp_originalProjection :
    firstDNCMarkedSectionInFirstBlowup τ hτ q ≫
      reesProjToBaseSpec (firstDNCOriginalCenter τ) =
    Spec.map (CommRingCat.ofHom (eval₂Hom (RingHom.id R) (fun i => τ * q i))) := by
  have hj : firstDNCActualTauChartι τ hτ ≫ reesProjToBaseSpec (firstDNCOriginalCenter τ) =
      Spec.map (CommRingCat.ofHom (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ))) :=
    reesActualChart_awayι_projToBaseSpec (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)
  rw [firstDNCMarkedSection_factorsThroughTauChart, Category.assoc, hj,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, firstDNCMarkedTauChartEval_comp_originalBase]

def firstDNCFirstBlowupToParameterSpec :
    Proj (ReesG (firstDNCOriginalCenter τ)) ⟶ Spec (.of R) :=
  reesProjToBaseSpec (firstDNCOriginalCenter τ) ≫
    Spec.map (CommRingCat.ofHom (C : R →+* firstDNCPoly R))

theorem firstDNCMarkedSection_isSectionOverParameter :
    firstDNCMarkedSectionInFirstBlowup τ hτ q ≫ firstDNCFirstBlowupToParameterSpec τ =
      𝟙 (Spec (.of R)) := by
  rw [firstDNCFirstBlowupToParameterSpec, ← Category.assoc,
    firstDNCMarkedSection_comp_originalProjection, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    eval₂Hom_comp_C, CommRingCat.ofHom_id, Spec.map_id]

end
end BiranII
