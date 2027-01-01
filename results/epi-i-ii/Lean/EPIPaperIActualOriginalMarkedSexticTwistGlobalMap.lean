import EPIPaperIActualOriginalMarkedSexticTwistLocalMaps
import EPISchemeNativeModuleOverlapMapGluing

/-! Real global map for the original Marked.point e from the plane twist to the pushforward of its
degree-six source twist, with the actual images of all three global
homogeneous coordinate powers. -/
noncomputable section
namespace EPI.Incidence.Coble.FirstNormalNativeLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame EPI.SchemeNativeModuleOverlapMapGluing
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K)

omit [CharZero K] in
theorem markedTargetPlaneChartCover : (⨆ i : Fin 3, markedTargetPlaneOpen K i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (markedTargetPlaneGrade K)
    (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) K)
    (MvPolynomial.irrelevant_eq_span_X (Fin 3) K).le

private abbrev liftedPlaneCover (i : ULift.{u} (Fin 3)) : (Proj (markedTargetPlaneGrade K)).Opens :=
  markedTargetPlaneOpen K i.down

omit [CharZero K] in
private theorem liftedPlaneCover_top : (⨆ i : ULift.{u} (Fin 3), liftedPlaneCover K i) = ⊤ := by
  apply top_unique
  intro x hx
  have hx' : x ∈ ⨆ i : Fin 3, markedTargetPlaneOpen K i :=
    (markedTargetPlaneChartCover K).ge hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx'
  exact Opens.mem_iSup.mpr ⟨ULift.up i,hi⟩

private def charts (d : ℕ) : CompatibleLinearMaps (liftedPlaneCover K)
    (markedTargetTwist K d) (markedPushedTwist K e d) where
  on i _ hi := markedTwistLocalMap K e i.down d hi
  restrict := by
    intro i V W j hV hW s
    exact markedTwistLocalMap_restrict K e i.down d (V := V) (W := W) j hV hW s
  agree i j V hi hj s := markedTwistLocalMap_agree K e i.down j.down d V hi hj s

def markedSexticTwistGlobalMap (d : ℕ) : markedTargetTwist K d ⟶ markedPushedTwist K e d :=
  glueNative (liftedPlaneCover K) (liftedPlaneCover_top K) (charts K e d)

theorem markedSexticTwistGlobalMap_on_chart (i : Fin 3) (d : ℕ)
    (V : (Proj (markedTargetPlaneGrade K)).Opens) (hi : V ≤ markedTargetPlaneOpen K i)
    (s : Γ(markedTargetTwist K d,V)) :
    (markedSexticTwistGlobalMap K e d).app V s = markedTwistLocalMap K e i d hi s := by
  change (glueNative (liftedPlaneCover K) (liftedPlaneCover_top K) (charts K e d)).app V s =
    (charts K e d).on (ULift.up i) V hi s
  exact glueNative_app_on_arbitrary_subopen (liftedPlaneCover K)
    (liftedPlaneCover_top K) (charts K e d) (ULift.up i) V hi s

theorem markedSexticTwistGlobalMap_on_global_coordinate (j : Fin 3) (d : ℕ) :
    (markedSexticTwistGlobalMap K e d).app ⊤ (markedTargetCoordinateFrame K j d ⊤) =
      markedLocalSourceFrame K e j d ⊤ := by
  let Y := Proj (markedTargetPlaneGrade K)
  let M := markedTargetTwist K d
  let N := markedPushedTwist K e d
  let f := markedSexticTwistGlobalMap K e d
  let s := markedTargetCoordinateFrame K j d (⊤ : Y.Opens)
  let t := markedLocalSourceFrame K e j d (⊤ : Y.Opens)
  let U := markedTargetPlaneOpen K
  let a (i : Fin 3) : U i ⟶ ⊤ := (U i).leTop
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := ⟨N.presheaf,N.isSheaf⟩
  change f.app ⊤ s = t
  apply F.eq_of_locally_eq' U ⊤ a (markedTargetPlaneChartCover K).ge
  intro i
  have h₁ : N.presheaf.map (a i).op (f.app ⊤ s) =
      f.app (U i) (M.presheaf.map (a i).op s) :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (a i).op) s).symm
  have hR : M.presheaf.map (a i).op s = markedTargetCoordinateFrame K j d (U i) :=
    homogeneousFrame_restrict (markedTargetPlaneGrade K) _ (a i)
  have hS : N.presheaf.map (a i).op t = markedLocalSourceFrame K e j d (U i) :=
    homogeneousFrame_restrict (markedBinaryGrade K) (homogeneousPower_degree (markedBinaryGrade K) (markedSexticForm_grade K e j) d)
      ((Opens.map (actualOriginalMarkedSexticToPlane K e).base).map (a i))
  exact h₁.trans ((congrArg (f.app (U i)).hom hR).trans
    ((markedSexticTwistGlobalMap_on_chart K e i d (U i) le_rfl _).trans
      ((markedTwistLocalMap_all_targetFrames K e i j d (U i) le_rfl).trans hS.symm)))

end EPI.Incidence.Coble.FirstNormalNativeLine
