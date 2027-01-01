import EPIPaperICommonMotionDualExact094
import EPIPaperICommonNormalDirectionsStalkEvaluation094
import EPIPaperICommonNormalDirectionsDualExact094

/-! I 2.6. Restriction of cotangent duals to the exceptional curves. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow EPI.Incidence.Coble.NormalPencil
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Evaluating vector fields on a section and on its germs. -/
variable (M : X.Modules) (a : unitLine X ⟶ M)

def atVector : functional M ⟶ unitLine X :=
  (λ_ (functional M)).inv ≫ (a ▷ functional M) ≫ evaluate M

theorem atVector_app (U : X.Opens) (φ : Γ(functional M,U)) :
    (atVector M a).app U φ = NormalDirections.Tangent.value M φ (a.app U (1 : Γ(X,U))) := by
  let z := tmulRight (𝟙_ X.Modules) φ (1 : Γ(X,U))
  have h : (λ_ (functional M)).hom ≫ atVector M a =
      (a ▷ functional M) ≫ evaluate M := by
    rw [atVector,Iso.hom_inv_id_assoc]
  have f := ConcreteCategory.congr_hom (congrArg (fun t => t.app U) h) z
  change (atVector M a).app U ((λ_ (functional M)).hom.app U z) =
    (evaluate M).app U ((a ▷ functional M).app U z) at f
  have e : (λ_ (functional M)).hom.app U z = φ :=
    (leftUnitor_hom_app_tmulRight (1 : Γ(X,U)) φ).trans (one_smul _ _)
  exact (congrArg ((atVector M a).app U).hom e.symm).trans
    (f.trans (congrArg ((evaluate M).app U).hom
      (whiskerRight_app_tmulRight (𝟙_ X.Modules) a φ (1 : Γ(X,U)))))

theorem atVector_stalk [M.IsFinitePresentation] (x : X)
    (v : (functional M).presheaf.stalk x) :
    (unitStalkLinearEquiv x).symm ((atVector M a).stalkₗ x v) =
      dualAt M x v (a.stalkₗ x (unitStalkLinearEquiv x 1)) := by
  obtain ⟨U,h,φ,rfl⟩ := (functional M).presheaf.exists_germ_eq v
  have e : unitStalkLinearEquiv x 1 =
      (unitLine X).presheaf.germ U x h (1 : Γ(X,U)) := by
    exact (unitStalkLinearEquiv x).eq_symm_apply.mp
      ((unitStalkLinearEquiv_symm_germ x U h 1).trans (map_one _)).symm
  have k := (congrArg (a.stalkₗ x) e).trans (a.stalkₗ_germ U x h (1 : Γ(X,U)))
  refine (congrArg (unitStalkLinearEquiv x).symm ((atVector M a).stalkₗ_germ U x h φ)).trans ?_
  refine (unitStalkLinearEquiv_symm_germ x U h ((atVector M a).app U φ)).trans ?_
  refine (congrArg (X.presheaf.germ U x h) (atVector_app M a U φ)).trans ?_
  refine (dualAt_germ M x U h φ (a.app U (1 : Γ(X,U)))).symm.trans ?_
  exact congrArg (dualAt M x _) k.symm
end

section
/-! Paper I, Proposition 2.6. Restricting a dual section to the curve on stalks. -/
variable (g : Y ⟶ X) (M : X.Modules) (y : Y)

abbrev rowDual : functional M ⟶ (pushforward g).obj (functional ((Scheme.Modules.pullback g).obj M)) :=
  transpose g M _ (𝟙 _)

theorem rowDual_value [M.IsFinitePresentation] [((Scheme.Modules.pullback g).obj M).IsFinitePresentation]
    (v : (functional M).presheaf.stalk (g y)) (z : M.presheaf.stalk (g y)) :
    dualAt ((Scheme.Modules.pullback g).obj M) y
        (directStalk g _ y ((rowDual g M).stalkₗ (g y) v)) (pullGerm g y M z) =
      g.stalkMap y (dualAt M (g y) v z) := by
  obtain ⟨U,h,a,b,rfl,rfl⟩ := pair_representatives (functional M) M (g y) v z
  rw [Hom.stalkₗ_germ,directStalk_germ,pullGerm_section,dualAt_germ M (g y) U h a b]
  refine (dualAt_germ ((Scheme.Modules.pullback g).obj M) y (g ⁻¹ᵁ U) h
    ((rowDual g M).app U a) (g.pullbackSections M U b)).trans ?_
  have t := transpose_value g M ((Scheme.Modules.pullback g).obj M) (𝟙 _) U a
    (g.pullbackSections M U b) b rfl
  refine (congrArg (Y.presheaf.germ (g ⁻¹ᵁ U) y h) t).trans ?_
  exact (g.germ_stalkMap_apply U y h (NormalDirections.Tangent.value M a b)).symm

theorem directStalk_map {P Q : Y.Modules} (f : P ⟶ Q)
    (u : ((pushforward g).obj P).presheaf.stalk (g y)) :
    directStalk g Q y (((pushforward g).map f).stalkₗ (g y) u) =
      f.stalkₗ y (directStalk g P y u) := by
  obtain ⟨U,h,t,rfl⟩ := ((pushforward g).obj P).presheaf.exists_germ_eq u
  rw [Hom.stalkₗ_germ,directStalk_germ,directStalk_germ]
  exact (f.stalkₗ_germ (g ⁻¹ᵁ U) y h t).symm
end

section
/-! Paper I, Proposition 2.6. Scalar readout on an embedded exceptional line. -/
variable (g : Y ⟶ X) (y : Y)

abbrev imageOfUnit : X.Modules := (pushforward g).obj (InvertibleSheaf.trivial Y).obj

abbrev trivialToUnit (Y : Scheme.{u}) :
    (InvertibleSheaf.trivial Y).obj ≅ unitLine Y :=
  TauCeti.SheafOfModules.freePUnitIsoUnit _

theorem iso_stalk_inverse {M N : Y.Modules} (e : M ≅ N) (z : M.presheaf.stalk y) :
    e.inv.stalkₗ y (e.hom.stalkₗ y z) = z := by
  have h := congrArg (fun t : M ⟶ M => t.stalkₗ y) e.hom_inv_id
  rw [Hom.stalkₗ_comp,Hom.stalkₗ_id] at h
  exact LinearMap.congr_fun h z

def readUnit : (imageOfUnit g).presheaf.stalk (g y) →+ Y.presheaf.stalk y :=
  ((unitStalkLinearEquiv y).symm.toAddMonoidHom.comp
    ((trivialToUnit Y).hom.stalkₗ y).toAddMonoidHom).comp
    (((InvertibleSheaf.trivial Y).obj.presheaf.stalkPushforward
      AddCommGrpCat g.base y).hom)

theorem readUnit_apply (z : (imageOfUnit g).presheaf.stalk (g y)) :
    readUnit g y z = (unitStalkLinearEquiv y).symm
      ((trivialToUnit Y).hom.stalkₗ y (directStalk g (InvertibleSheaf.trivial Y).obj y z)) :=
  rfl

theorem readUnit_injective [IsClosedImmersion g] : Function.Injective (readUnit g y) := by
  intro u v h
  rw [readUnit_apply,readUnit_apply] at h
  apply directStalk_injective g (InvertibleSheaf.trivial Y).obj y
  have e := congrArg ((trivialToUnit Y).inv.stalkₗ y) ((unitStalkLinearEquiv y).symm.injective h)
  rwa [iso_stalk_inverse,iso_stalk_inverse] at e
end

section
/-! Paper I, Proposition 2.6. Restriction to an exceptional coordinate is restriction of scalars. -/
variable (g : Y ⟶ X) (M : X.Modules)
  (a : unitLine Y ⟶ (Scheme.Modules.pullback g).obj M)

/-- First restrict the field to the closed curve and then read the
coordinate on a pulled-back covector. -/
def readCovector : functional M ⟶ imageOfUnit g :=
  rowDual g M ≫ (pushforward g).map (atVector _ a ≫ (trivialToUnit Y).inv)

theorem readCovector_stalk [M.IsFinitePresentation]
    [((Scheme.Modules.pullback g).obj M).IsFinitePresentation]
    (y : Y) (v : (functional M).presheaf.stalk (g y)) (z : M.presheaf.stalk (g y))
    (eq : a.stalkₗ y (unitStalkLinearEquiv y 1) = pullGerm g y M z) :
    readUnit g y ((readCovector g M a).stalkₗ (g y) v) =
      g.stalkMap y (dualAt M (g y) v z) := by
  rw [readUnit_apply,readCovector,Hom.stalkₗ_comp,LinearMap.comp_apply,
    directStalk_map,Hom.stalkₗ_comp,LinearMap.comp_apply]
  have e : ∀ b : (unitLine Y).presheaf.stalk y, (trivialToUnit Y).hom.stalkₗ y
      ((trivialToUnit Y).inv.stalkₗ y b) = b :=
    iso_stalk_inverse y (trivialToUnit Y).symm
  rw [e,atVector_stalk,eq]
  exact rowDual_value g M y v z
end

end
end EPI.Incidence.PlaneMotion
