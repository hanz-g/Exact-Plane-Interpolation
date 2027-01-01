import EPIPaperIActualRelativeMarkedExceptionalProjectiveLine
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! The actual positive divisor twist O(r E_j) on the original relative
blowup has negative degree -r on its own actual exceptional and no
sections there for r>0, even over nonreduced parameter rings. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Marked hiding X
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j)
private abbrev G (S : Type u) [CommRing S] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)

def originalRelativeExceptionalPositiveTwist (r : ℕ) : InvertibleSheaf (Surface W) :=
  ((ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf.dual).objTensorPow r

include L in
theorem actual_relative_marked_exceptional_positive_twist_restriction (r : ℕ) :
    let E := ExceptionalWeight.point W j
    let P := originalRelativeExceptionalPositiveTwist d (j := j) r
    ∃ e : projectiveLine R ≅ E.subscheme,
      IsPullback (e.hom ≫ E.subschemeι) (projectiveLine R ↘ Spec (.of R))
        (down W) (markedPoint (W j)) ∧
      Nonempty ((Scheme.Modules.pullback (e.hom ≫ E.subschemeι)).obj P.obj ≅
        Proj.twistingSheaf (G R) (-(r : ℤ))) ∧
      (0 < r → Subsingleton Γ((Scheme.Modules.pullback E.subschemeι).obj P.obj, ⊤)) := by
  intro E P
  obtain ⟨e,he,⟨eOne⟩⟩ := actual_relative_marked_exceptional_projective_line d L
  let i := e.hom ≫ E.subschemeι
  let I := (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf
  let T : InvertibleSheaf (projectiveLine R) := ⟨Proj.twistingSheaf (G R) 1,inferInstance⟩
  let N : InvertibleSheaf (projectiveLine R) :=
    ⟨Proj.twistingSheaf (G R) (-(r : ℤ)),inferInstance⟩
  have hOne : LineBundleClass.pullback i (mk I) = mk T := by
    rw [pullback_mk,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj]
    exact ⟨eqToIso (congrArg ((Scheme.Modules.pullback i).obj)
      (IsEffectiveCartier.toInvertibleSheaf_obj
        (ExceptionalWeight.one_component d j).isEffectiveCartier)) ≪≫ eOne⟩
  have hTw : mk N = mk T ^ (-(r : ℤ)) :=
    TauCeti.SymmetricAlgebra.lineBundleClass_twistingSheaf_eq_zpow R (Fin 2 → R) (-(r : ℤ))
  have hClass : mk ((InvertibleSheaf.pullback i).obj P) = mk N := by
    change mk ((InvertibleSheaf.pullback i).obj (I.dual.objTensorPow r)) = mk N
    rw [← pullback_mk,mk_objTensorPow,← inv_mk,pullback_pow,pullback_inv,hOne,hTw,
      zpow_neg,zpow_natCast,inv_pow]
  obtain ⟨ePow⟩ := mk_eq_mk_iff.mp hClass
  have isoPow : (Scheme.Modules.pullback i).obj P.obj ≅ Proj.twistingSheaf (G R) (-(r : ℤ)) :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj i P)).symm ≪≫ ePow
  refine ⟨e,he,⟨isoPow⟩,?_⟩
  intro hr
  let M := (Scheme.Modules.pullback E.subschemeι).obj P.obj
  let isoTop := ((Scheme.Modules.pullbackComp e.hom E.subschemeι).app P.obj) ≪≫ isoPow
  have hInjective : Function.Injective
      (e.hom.pullbackSectionsLE M ⊤ ⊤ e.hom.preimage_top.ge) := by
    intro s t hst
    have hres : (homOfLE e.hom.preimage_top.ge :
        (⊤ : (projectiveLine R).Opens) ⟶ e.hom ⁻¹ᵁ ⊤) =
        eqToHom e.hom.preimage_top.symm := Subsingleton.elim _ _
    simp only [Scheme.Hom.pullbackSectionsLE_apply, hres] at hst
    exact (e.hom.bijective_pullbackSections_of_le_opensRange M ⊤ (by
      simp only [Scheme.Hom.opensRange_of_isIso,le_rfl])).1
      ((ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullback e.hom).obj M).presheaf.map
          (eqToHom e.hom.preimage_top.symm).op)).injective hst)
  refine ⟨fun s t ↦ hInjective
    ((ConcreteCategory.bijective_of_isIso (isoTop.hom.app ⊤)).injective ?_)⟩
  have hn : -(r : ℤ) < 0 := by omega
  exact (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hn
    (Pi.basisFun R (Fin 2)) _).trans
    (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hn
      (Pi.basisFun R (Fin 2)) _).symm

end
end EPI.Incidence.Coble.RelativeExceptional
