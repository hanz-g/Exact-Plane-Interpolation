import EPIPaperISexticOriginalCobleOldExceptionalFibreActualTwoCuts
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualLeft
import EPIPaperISexticOriginalCobleOldSeparatorPlaneProjection
import EPIPaperISexticOriginalCobleOldPulledTwistOpenFrame

/-! The plane-twist factor on the whole actual E_i uses the very same
original first plane coordinate frame. All its points lie over that
actual A chart, and the pullback is the original native pullback—not
an unspecified trivialization of an unrelated degree-zero bundle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open Scheme.Modules
open EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (π K) (μ K i)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev U := (π K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K 0)
private abbrev M (n : ℤ) := (Scheme.Modules.pullback (π K)).obj (Proj.twistingSheaf (planeGrade K) n)

theorem original_coble_whole_old_Ei_over_actual_plane_A (i : Fin 10) (x : E K i) :
    p K i x ∈ U K := by
  let e := originalCobleOldExceptionalLeftFibreIso K i
  let y := e.inv x
  let f : OriginalCobleOldExceptionalLeftFibre K i ⟶ Y K :=
    Limits.pullback.fst (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K))
      (originalCobleOldMarkedAffineFieldPoint K i) ≫ originalCobleOldLeftEmbedding K
  obtain ⟨s,t,hs,hKeep,_,hI,ht,hCover⟩ :=
    originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts K i
  have hy : y ∈ ⨆ j : Fin 2, f ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t j) s).val :=
    hCover.ge (Opens.mem_top y)
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hy
  have hOver : e.hom ≫ p K i = f := (originalCobleOldExceptionalLeftFibreIso_over_both K i).1
  have hEval : e.hom (e.inv x) = x :=
    (Scheme.Hom.comp_apply e.inv e.hom x).symm.trans
      (congrArg (fun q : E K i ⟶ E K i => q x) e.inv_hom_id)
  have hyx : f y = p K i x :=
    (congrArg (fun q : OriginalCobleOldExceptionalLeftFibre K i ⟶ Y K => q y) hOver).symm.trans
      ((Scheme.Hom.comp_apply e.hom (p K i) y).trans (congrArg (p K i) hEval))
  have hfy : f y ∈ U K :=
    (original_coble_same_separator_principal_open_is_over_actual_plane_A K (t b) s)
      (show f y ∈ (originalCobleOldSeparatorAffineOpen K (t b) s).val from hb)
  exact hyx ▸ hfy

def originalCobleWholeOldEiPlaneFrameFromActualOpen
    (i : Fin 10) (n : ℤ) (a : E K i ⟶ (U K).toScheme) (ha : a ≫ (U K).ι = p K i) :
    O (E K i) ≅ (Scheme.Modules.pullback (p K i)).obj (M K n) :=
  let L := M K n
  let e : O (U K).toScheme ≅ L.restrict (U K).ι :=
    originalCobleOld_pulled_plane_twist_chart_iso K n 0
  (EPI.ActualPullbackOpenFrame.pullbackUnitIso a).symm ≪≫
    (Scheme.Modules.pullback a).mapIso (e ≪≫ (restrictFunctorIsoPullback (U K).ι).app L) ≪≫
    (pullbackComp a (U K).ι).app L ≪≫ (pullbackCongr ha).app L

theorem original_coble_whole_old_Ei_plane_twist_same_original_A_frame
    (i : Fin 10) (n : ℤ) :
    ∃ (a : E K i ⟶ (U K).toScheme) (ha : a ≫ (U K).ι = p K i)
      (e : O (E K i) ≅ (Scheme.Modules.pullback (p K i)).obj (M K n)),
      e = originalCobleWholeOldEiPlaneFrameFromActualOpen K i n a ha := by
  have hRange : Set.range (p K i) ⊆ Set.range (U K).ι := by
    rintro z ⟨x,rfl⟩
    exact ⟨⟨p K i x,original_coble_whole_old_Ei_over_actual_plane_A K i x⟩,rfl⟩
  let a := IsOpenImmersion.lift (U K).ι (p K i) hRange
  have ha : a ≫ (U K).ι = p K i := IsOpenImmersion.lift_fac _ _ _
  exact ⟨a,ha,originalCobleWholeOldEiPlaneFrameFromActualOpen K i n a ha,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
