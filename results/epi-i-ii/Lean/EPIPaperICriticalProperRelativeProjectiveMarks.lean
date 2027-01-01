import EPIPaperICriticalProperRelativeProjectiveX0Affine
import EPIPaperICriticalActualRelativeTenMarkCenter
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The exact ordered original DVR marks as closed sections of the proper
projective ambient plane, and their genuine pullback to the previously
verified X₀ affine open. The pulled-back ideal is precisely the preexisting
relative Rees mark, not an externally supplied comparison. -/
namespace EPIPaperI.CriticalProperRelativeProjectiveMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {k : Type u} [Field k]

def originalMarkEval (p : Marks k) (i : Fin 10) : Plane k →+* Base k :=
  MvPolynomial.eval (markCoordinate (p i))

theorem original_mark_eval_ker (p : Marks k) (i : Fin 10) :
    RingHom.ker (originalMarkEval p i) = mark p i := by
  let e := originalMarkEval p i
  let q : Plane k →+* Plane k ⧸ mark p i := Ideal.Quotient.mk (mark p i)
  have hcomp : (q.comp (C : Base k →+* Plane k)).comp e = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change q (C (MvPolynomial.eval (markCoordinate (p i)) (C r))) = q (C r)
      rw [MvPolynomial.eval_C]
    · intro a
      change q (C (MvPolynomial.eval (markCoordinate (p i)) (X a))) = q (X a)
      rw [MvPolynomial.eval_X]
      exact (Ideal.Quotient.eq.mpr (axis_mem_mark p i a)).symm
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro F hF
    have h0 : e F = 0 := RingHom.mem_ker.mp hF
    have h := RingHom.congr_fun hcomp F
    change q (C (e F)) = q F at h
    rw [h0, map_zero, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · rintro F ⟨a, rfl⟩
    apply RingHom.mem_ker.mpr
    change MvPolynomial.eval (markCoordinate (p i)) (X a - C (markCoordinate (p i) a)) = 0
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]

def originalAffineMark (p : Marks k) (i : Fin 10) :
    Spec (CommRingCat.of (Base k)) ⟶ AffinePlane (Base k) :=
  Spec.map (CommRingCat.ofHom (originalMarkEval p i))

def originalProjectiveMark (p : Marks k) (i : Fin 10) :
    Spec (CommRingCat.of (Base k)) ⟶ Proj (planeGrading (Base k)) :=
  originalAffineMark p i ≫ xZeroParameterization (Base k)

theorem original_projective_mark_section (p : Marks k) (i : Fin 10) :
    originalProjectiveMark p i ≫ Proj.toSpecCoeff (planeGrading (Base k)) =
      𝟙 (Spec (CommRingCat.of (Base k))) := by
  have he : (originalMarkEval p i).comp (C : Base k →+* Plane k) = RingHom.id _ := by
    apply RingHom.ext
    intro r
    change MvPolynomial.eval (R := Base k) (markCoordinate (p i)) (C r : Plane k) = r
    exact MvPolynomial.eval_C (f := markCoordinate (p i)) r
  rw [originalProjectiveMark, Category.assoc, xZeroParameterization_over_base,
    originalAffineMark, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  exact Spec.map_id _

theorem original_projective_mark_isClosedImmersion (p : Marks k) (i : Fin 10) :
    IsClosedImmersion (originalProjectiveMark p i) := by
  let g := Proj.toSpecCoeff (planeGrading (Base k))
  let f := originalProjectiveMark p i
  let _ : IsClosedImmersion (f ≫ g) := by
    rw [original_projective_mark_section p i]
    infer_instance
  exact IsClosedImmersion.of_comp f g

theorem original_projective_mark_actual_X0_pullback (p : Marks k) (i : Fin 10) :
    IsPullback (originalAffineMark p i) (𝟙 (Spec (CommRingCat.of (Base k))))
      (xZeroParameterization (Base k)) (originalProjectiveMark p i) := by
  let _ : IsOpenImmersion (xZeroParameterization (Base k)) :=
    xZeroParameterization_isOpenImmersion (Base k)
  exact IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩

theorem original_projective_mark_ideal_on_actual_X0 (p : Marks k) (i : Fin 10) :
    (originalProjectiveMark p i).ker.comap (xZeroParameterization (Base k)) =
      Scheme.IdealSheafData.ofIdealTop
        ((mark p i).map (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom) := by
  let f := originalProjectiveMark p i
  let g := originalAffineMark p i
  let j := xZeroParameterization (Base k)
  let _ : IsOpenImmersion j := xZeroParameterization_isOpenImmersion (Base k)
  let _ : IsClosedImmersion f := original_projective_mark_isClosedImmersion p i
  have hf : f.ker.comap j = g.ker := by
    ext W : 2
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f g
      (𝟙 (Spec (CommRingCat.of (Base k)))) j (original_projective_mark_actual_X0_pullback p i) W).symm
  exact hf.trans (by
    change (Spec.map (CommRingCat.ofHom (originalMarkEval p i))).ker = _
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, original_mark_eval_ker])

end
end EPIPaperI.CriticalProperRelativeProjectiveMarks
