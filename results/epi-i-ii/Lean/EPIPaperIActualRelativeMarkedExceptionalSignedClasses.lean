import EPIPaperIActualRelativeMarkedExceptionalProjectiveLine
import EPIActualBlowupTwistDescent
import EPIActualCartierRestriction
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! All marked Picard factors on the actual original relative blowup:
the plane twist and other labelled exceptional ideals restrict trivially
to E_j, while its own ideal restricts to O(1). Consequently the class
of the original signed sum (d;m_i) restricts to O(m_j). -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Marked hiding X
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

private abbrev G (R : Type u) [CommRing R] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

def originalRelativeMarkedPlaneTwist (R : Type u) [CommRing R] (n : ℤ) :
    InvertibleSheaf (Plane R) :=
  EPI.ActualNormalConnecting.bundle (Proj.twistingSheaf (graded R 2) n)
    (Hartogs.twist_frames R n)

theorem actual_relative_marked_plane_twist_at_mark {R : Type u} [CommRing R]
    (w : Fin 2 → R) (n : ℤ) :
    LineBundleClass.pullback (markedPoint w) (mk (originalRelativeMarkedPlaneTwist R n)) = 1 := by
  let U := Proj.basicOpen (graded R 2) (X (0 : Fin 3))
  have hRange : Set.range (markedPoint w) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change markedPoint w x ∈ U
    rw [show U = (front R).opensRange from (inclusion_range R (0 : Fin 3)).symm]
    exact ⟨atMark w x,rfl⟩
  let q := IsOpenImmersion.lift U.ι (markedPoint w) hRange
  have hq : q ≫ U.ι = markedPoint w := IsOpenImmersion.lift_fac _ _ _
  have hU : LineBundleClass.pullback U.ι (mk (originalRelativeMarkedPlaneTwist R n)) = 1 := by
    apply LineBundleClass.pullback_ι_mk_eq_one
    change SheafOfModules.free (R := (Plane R).ringCatSheaf.over U) PUnit ≅
      (Proj.twistingSheaf (graded R 2) n).over U
    exact TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
      Proj.twistingSheaf.chartIso n (X (0 : Fin 3)) (lin R (0 : Fin 3)) U le_rfl
  rw [← hq,← pullback_comp,hU,pullback_one]

variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j)

include L in
theorem actual_relative_marked_exceptional_other_class
    (e : projectiveLine R ≅ (ExceptionalWeight.point W j).subscheme)
    (he : IsPullback (e.hom ≫ (ExceptionalWeight.point W j).subschemeι)
      (projectiveLine R ↘ Spec (.of R)) (down W) (markedPoint (W j)))
    (k : Ten) (hk : k ≠ j) :
    LineBundleClass.pullback (e.hom ≫ (ExceptionalWeight.point W j).subschemeι)
      (mk (ExceptionalWeight.one_component d k).isEffectiveCartier.toInvertibleSheaf) = 1 := by
  let i := e.hom ≫ (ExceptionalWeight.point W j).subschemeι
  let I := ExceptionalWeight.point W k
  have hI : I.comap i = 1 := by
    apply ExceptionalWeight.avoid
    intro x y hxy
    have hxy' : markedPoint (W k) y =
        markedPoint (W j) ((projectiveLine R ↘ Spec (.of R)) x) := hxy.trans
      (congrArg (fun f : projectiveLine R ⟶ Plane R => f x) he.w)
    have hmem : markedPoint (W j) ((projectiveLine R ↘ Spec (.of R)) x) ∈ Set.range (around L) :=
      (hits_iff (k := j) L ((projectiveLine R ↘ Spec (.of R)) x)).mpr rfl
    exact hk ((hits_iff (k := k) L y).mp (hxy'.symm ▸ hmem))
  have hTop : I.comap i = ⊤ := hI.trans one_eq_top
  have hCart : (I.comap i).IsEffectiveCartier :=
    hTop.symm ▸ isEffectiveCartier_top (projectiveLine R)
  exact ((ExceptionalWeight.one_component d k).isEffectiveCartier.pullback_mk_toInvertibleSheaf
    hCart).trans ((mk_toInvertibleSheaf_congr hCart (isEffectiveCartier_top _) hTop).trans
      mk_toInvertibleSheaf_top)

include L in
theorem actual_relative_marked_exceptional_all_signed_classes :
    let E := ExceptionalWeight.point W j
    ∃ e : projectiveLine R ≅ E.subscheme,
      IsPullback (e.hom ≫ E.subschemeι) (projectiveLine R ↘ Spec (.of R))
        (down W) (markedPoint (W j)) ∧
      ∀ (n : ℤ) (m : Ten → ℤ),
      LineBundleClass.pullback (e.hom ≫ E.subschemeι)
        (LineBundleClass.pullback (down W) (mk (originalRelativeMarkedPlaneTwist R n)) *
          ∏ k, mk (ExceptionalWeight.one_component d k).isEffectiveCartier.toInvertibleSheaf ^ m k) =
        mk (⟨Proj.twistingSheaf (G R) (m j), inferInstance⟩ :
          InvertibleSheaf (projectiveLine R)) := by
  intro E
  obtain ⟨e,he,⟨eOne⟩⟩ := actual_relative_marked_exceptional_projective_line d L
  let i := e.hom ≫ E.subschemeι
  let T : InvertibleSheaf (projectiveLine R) := ⟨Proj.twistingSheaf (G R) 1,inferInstance⟩
  have hOwn : LineBundleClass.pullback i
      (mk (ExceptionalWeight.one_component d j).isEffectiveCartier.toInvertibleSheaf) = mk T := by
    rw [pullback_mk,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj,
      IsEffectiveCartier.toInvertibleSheaf_obj]
    exact ⟨eOne⟩
  refine ⟨e,he,?_⟩
  intro n m
  have hPlane : LineBundleClass.pullback i
      (LineBundleClass.pullback (down W) (mk (originalRelativeMarkedPlaneTwist R n))) = 1 := by
    rw [pullback_comp,show i ≫ down W =
      (projectiveLine R ↘ Spec (.of R)) ≫ markedPoint (W j) from he.w,
      ← pullback_comp,actual_relative_marked_plane_twist_at_mark,pullback_one]
  have hProd : LineBundleClass.pullback i
      (∏ k, mk (ExceptionalWeight.one_component d k).isEffectiveCartier.toInvertibleSheaf ^ m k) =
        mk T ^ m j := by
    change (pullbackHom i) (∏ k, mk (ExceptionalWeight.one_component d k).isEffectiveCartier.toInvertibleSheaf ^ m k) = _
    rw [map_prod]
    simp only [pullbackHom_apply,pullback_zpow]
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [hOwn]
    · intro k _ hk
      rw [actual_relative_marked_exceptional_other_class d L e he k hk,one_zpow]
  rw [pullback_mul,hPlane,hProd,one_mul]
  exact (TauCeti.SymmetricAlgebra.lineBundleClass_twistingSheaf_eq_zpow R
    (Fin 2 → R) (m j)).symm

end
end EPI.Incidence.Coble.RelativeExceptional
