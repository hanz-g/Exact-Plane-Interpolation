import EPIPaperIActualRelativeMarkedExceptionalSignedClasses
import EPIPaperIActualRelativeMarkedExceptionalPositiveTwistRestriction
import EPISectionThroughIdeal
import BiranIINativeClosedLineSourceIso
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence

/-! The actual fixed exceptional step on the original relative marked
surface. A line of the literal signed class with negative coefficient at
the marked exceptional admits the actual ideal-multiplication insertion
on global sections bijectively. The domain is the literal tensor with
the same original exceptional ideal, not a new line with matching rank. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Marked hiding X
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j)
private abbrev G (S : Type u) [CommRing S] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)

include L in
theorem actual_relative_marked_signed_fixed_exceptional_step
    (M : InvertibleSheaf (Surface W)) (n : ℤ) (m : Ten → ℤ)
    (hM : mk M = LineBundleClass.pullback (down W)
        (mk (originalRelativeMarkedPlaneTwist R n)) *
      ∏ k, mk (ExceptionalWeight.one_component d k).isEffectiveCartier.toInvertibleSheaf ^ m k)
    (hm : m j < 0) :
    Function.Bijective
      ((Hartogs.includeIdeal M.obj (ExceptionalWeight.point W j)).app ⊤) := by
  let E := ExceptionalWeight.point W j
  obtain ⟨e,_he,hClass⟩ := actual_relative_marked_exceptional_all_signed_classes d L
  let i := e.hom ≫ E.subschemeι
  let T : InvertibleSheaf (projectiveLine R) :=
    ⟨Proj.twistingSheaf (G R) (m j),inferInstance⟩
  have hT : mk ((InvertibleSheaf.pullback i).obj M) = mk T := by
    rw [← pullback_mk,hM]
    exact hClass n m
  obtain ⟨u⟩ := mk_eq_mk_iff.mp hT
  let v : (Scheme.Modules.pullback i).obj M.obj ≅ T.obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj i M)).symm ≪≫ u
  have hZ : Subsingleton Γ((Scheme.Modules.pullback i).obj M.obj,i ⁻¹ᵁ ⊤) := by
    rw [i.preimage_top]
    refine ⟨fun a b ↦ (ConcreteCategory.bijective_of_isIso (v.hom.app ⊤)).injective ?_⟩
    exact (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hm
      (Pi.basisFun R (Fin 2)) _).trans
      (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hm
        (Pi.basisFun R (Fin 2)) _).symm
  let A := (Scheme.Modules.pullback i).obj M.obj
  let eSec : Γ(nativePushPullLine i M.obj,⊤) ≃ Γ(A,i ⁻¹ᵁ ⊤) :=
    Equiv.cast (congrArg (fun B : AddCommGrpCat.{u} ↦ (B : Type u))
      (pushforward_obj_obj i A ⊤))
  have hZero : Subsingleton Γ(nativePushPullLine i M.obj,⊤) :=
    ⟨fun a b ↦ eSec.injective (hZ.elim _ _)⟩
  let q := nativeClosedLineIsoOfSourceIso e E.subschemeι M.obj
  have hQ : Subsingleton Γ(nativePushPullLine E.subschemeι M.obj,⊤) :=
    ⟨fun a b ↦ (ConcreteCategory.bijective_of_isIso (q.hom.app ⊤)).injective
      (hZero.elim _ _)⟩
  let F := (InvertibleSheaf.toFiniteLocallyFree (Surface W)).obj M
  let _ : IsIso (E.tensorPushforwardSubschemeHom M.obj) :=
    E.isIso_tensorPushforwardSubschemeHom F
  let S := (ShortComplex.mk _ _ E.sheafι_toPushforwardSubscheme).map
    (tensorLeft M.obj)
  have hExact : S.ShortExact := E.shortExact_tensor_toPushforwardSubscheme M.obj
  have hS3 : Subsingleton Γ(S.X₃,⊤) := by
    change Subsingleton Γ(M.obj ⊗ E.pushforwardSubscheme,⊤)
    exact ⟨fun a b ↦ (ConcreteCategory.bijective_of_isIso
      ((E.tensorPushforwardSubschemeHom M.obj).app ⊤)).injective (hQ.elim _ _)⟩
  let _ : Mono S.f := hExact.mono_f
  have hBij : Function.Bijective (S.f.app ⊤) := by
    refine ⟨Scheme.Modules.sections_injective S.f,?_⟩
    intro a
    have ha : S.g.app ⊤ a = 0 := hS3.elim _ _
    exact (Scheme.Modules.exact_sections hExact a).mp ha
  change Function.Bijective ((M.obj ◁ E.sheafι ≫ (ρ_ M.obj).hom).app ⊤)
  rw [Scheme.Modules.Hom.comp_app]
  exact (ConcreteCategory.bijective_of_isIso ((ρ_ M.obj).hom.app ⊤)).comp hBij

end
end EPI.Incidence.Coble.RelativeExceptional
