import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! A thin native affine associated-sheaf pullback comparison, using
only pinned Mathlib tilde/global-section and scalar extension adjunctions.
This is the same affine base-change construction as the relevant
fragment of Tau Ceti Modules.Tilde.Basic (Apache-2.0), without dragging
in the unrelated modern normal-cone/finite-presentation dependency
closure. Retain the literal unit tensor readback. -/
noncomputable section
namespace EPI.ActualAffineTildePullbackThin
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

def actualPushforwardCompModuleSpecΓ :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))

/-- Native pullback of the associated sheaf is the associated
sheaf of the exact scalar extension, using the original Spec arrow. -/
def actualTildeFunctorCompPullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  Adjunction.leftAdjointUniq
    (((tilde.adjunction (R := R)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
        (actualPushforwardCompModuleSpecΓ φ))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S)))

theorem actual_unit_tilde_pullback_iso_hom_app (M : ModuleCat.{u} R) :
    (tilde.adjunction (R := R)).unit.app M ≫
      (moduleSpecΓFunctor (R := R)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)) ≫
      (actualPushforwardCompModuleSpecΓ φ).hom.app _ ≫
      (ModuleCat.restrictScalars φ.hom).map
        ((moduleSpecΓFunctor (R := S)).map ((actualTildeFunctorCompPullbackIso φ).hom.app M)) =
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map ((tilde.adjunction (R := S)).unit.app _) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (((tilde.adjunction (R := R)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
        (actualPushforwardCompModuleSpecΓ φ))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))) M
  simp only [Adjunction.comp_unit_app,Functor.comp_map] at h
  exact h

theorem actual_tilde_pullback_iso_hom_unit_toOpen (M : ModuleCat.{u} R) (m : M) :
    dsimp% only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj,
      CategoryTheory.sheafCompose_obj_obj, CommRingCat.forgetToRingCat_obj]
    (((actualTildeFunctorCompPullbackIso φ).hom.app M).val.app (.op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)).val.app
          (.op ⊤) (tilde.toOpen M ⊤ m)) =
      tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj M) ⊤ ((1 : S) ⊗ₜ[R,φ.hom] m)) := by
  exact ConcreteCategory.congr_hom (actual_unit_tilde_pullback_iso_hom_app φ M) m

end EPI.ActualAffineTildePullbackThin
