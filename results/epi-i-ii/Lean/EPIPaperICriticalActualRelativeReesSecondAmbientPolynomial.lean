import EPIPaperICriticalActualRelativeReesSecondOpenChart

/-! Actual structural sections on the original mod-t² relative Rees
scheme. This uses the literal plane projection on the pullback. It is
not a substitute for the projective twisting-sheaf frame. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualMarkedCutSecondOrder EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section
universe u
variable {k : Type u} [Field k]

def originalReesSecondToPlane (p : Marks k) :
    OriginalReesSecond p ⟶ Spec (CommRingCat.of (Plane k)) :=
  pullback.fst (originalReesToDVR p) (originalDVRSecond k) ≫ projection p

theorem originalSecondCut_projection_literally
    (p : Marks k) (i : Fin 10) (a : Fin 2) :
    originalCutSecondOpenMap p i a ≫ originalReesSecondToPlane p =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (cutSecondIdeal p i a)).comp (cutCoeff p i a))) := by
  unfold originalReesSecondToPlane
  rw [← Category.assoc, (original_cut_second_openMap_readback p i a).1, Category.assoc,
    cutInclusion_projection]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (cutSecondIdeal p i a))) ≫
      Spec.map (CommRingCat.ofHom (cutCoeff p i a)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

def originalSecondPolynomialSection (p : Marks k) :
    CommRingCat.of (Plane k) ⟶ Γ(OriginalReesSecond p, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv ≫ (originalReesSecondToPlane p).appTop

theorem originalSecondPolynomialSection_readback
    (p : Marks k) (i : Fin 10) (a : Fin 2) :
    originalSecondPolynomialSection p ≫ (originalCutSecondOpenMap p i a).appTop =
      CommRingCat.ofHom ((Ideal.Quotient.mk (cutSecondIdeal p i a)).comp (cutCoeff p i a)) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (CutSecond p i a))).inv := by
  unfold originalSecondPolynomialSection
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, originalSecondCut_projection_literally]
  exact (Scheme.ΓSpecIso_inv_naturality _).symm

end
end EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
