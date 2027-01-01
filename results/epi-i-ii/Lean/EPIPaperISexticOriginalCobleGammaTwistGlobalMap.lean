import EPIPaperISexticOriginalCobleGammaTwistLocalMaps
import EPISchemeNativeModuleOverlapMapGluing

/-! Real global map from the plane twist to the pushforward of its
degree-six source twist, with the actual images of all three global
homogeneous coordinate powers. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame EPI.SchemeNativeModuleOverlapMapGluing
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem originalGammaPlaneChartCover : (⨆ i : Fin 3, literalGammaPlaneOpen K i) = ⊤ :=
  literalSexticOriginalPlane_standardCover K

private abbrev liftedPlaneCover (i : ULift.{u} (Fin 3)) : (Proj (planeGrade K)).Opens :=
  literalGammaPlaneOpen K i.down

private theorem liftedPlaneCover_top : (⨆ i : ULift.{u} (Fin 3), liftedPlaneCover K i) = ⊤ := by
  apply top_unique
  intro x hx
  have hx' : x ∈ ⨆ i : Fin 3, literalGammaPlaneOpen K i :=
    (originalGammaPlaneChartCover K).ge hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx'
  exact Opens.mem_iSup.mpr ⟨ULift.up i,hi⟩

private def charts (d : ℕ) : CompatibleLinearMaps (liftedPlaneCover K)
    (gammaTargetTwist K d) (gammaPushedTwist K d) where
  on i _ hi := gammaTwistLocalMap K i.down d hi
  restrict := by
    intro i V W j hV hW s
    exact gammaTwistLocalMap_restrict K i.down d (V := V) (W := W) j hV hW s
  agree i j V hi hj s := gammaTwistLocalMap_agree K i.down j.down d V hi hj s

def originalGammaTwistGlobalMap (d : ℕ) : gammaTargetTwist K d ⟶ gammaPushedTwist K d :=
  glueNative (liftedPlaneCover K) (liftedPlaneCover_top K) (charts K d)

theorem originalGammaTwistGlobalMap_on_chart (i : Fin 3) (d : ℕ)
    (V : (Proj (planeGrade K)).Opens) (hi : V ≤ literalGammaPlaneOpen K i)
    (s : Γ(gammaTargetTwist K d,V)) :
    (originalGammaTwistGlobalMap K d).app V s = gammaTwistLocalMap K i d hi s := by
  change (glueNative (liftedPlaneCover K) (liftedPlaneCover_top K) (charts K d)).app V s =
    (charts K d).on (ULift.up i) V hi s
  exact glueNative_app_on_arbitrary_subopen (liftedPlaneCover K)
    (liftedPlaneCover_top K) (charts K d) (ULift.up i) V hi s

theorem originalGammaTwistGlobalMap_on_global_coordinate (j : Fin 3) (d : ℕ) :
    (originalGammaTwistGlobalMap K d).app ⊤ (gammaTargetCoordinateFrame K j d ⊤) =
      gammaLocalSourceFrame K j d ⊤ := by
  let Y := Proj (planeGrade K)
  let M := gammaTargetTwist K d
  let N := gammaPushedTwist K d
  let f := originalGammaTwistGlobalMap K d
  let s := gammaTargetCoordinateFrame K j d (⊤ : Y.Opens)
  let t := gammaLocalSourceFrame K j d (⊤ : Y.Opens)
  let U := literalGammaPlaneOpen K
  let a (i : Fin 3) : U i ⟶ ⊤ := (U i).leTop
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := ⟨N.presheaf,N.isSheaf⟩
  change f.app ⊤ s = t
  apply F.eq_of_locally_eq' U ⊤ a (originalGammaPlaneChartCover K).ge
  intro i
  have h₁ : N.presheaf.map (a i).op (f.app ⊤ s) =
      f.app (U i) (M.presheaf.map (a i).op s) :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (a i).op) s).symm
  have hR : M.presheaf.map (a i).op s = gammaTargetCoordinateFrame K j d (U i) :=
    homogeneousFrame_restrict (planeGrade K) _ (a i)
  have hS : N.presheaf.map (a i).op t = gammaLocalSourceFrame K j d (U i) :=
    homogeneousFrame_restrict (grade K) (homogeneousPower_degree (grade K) (forms_grade K j) d)
      ((Opens.map (literalSexticOriginalToPlane K).base).map (a i))
  exact h₁.trans ((congrArg (f.app (U i)).hom hR).trans
    ((originalGammaTwistGlobalMap_on_chart K i d (U i) le_rfl _).trans
      ((gammaTwistLocalMap_all_targetFrames K i j d (U i) le_rfl).trans hS.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
