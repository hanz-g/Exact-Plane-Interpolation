import EPIPaperICommonMotionAtlasDifferential094
import EPIPaperICommonMotionEulerSequence094

/-! I 2.6. Evaluation, restriction and addition of global fields. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra

section
/-! Paper I, Proposition 2.6. Global vector fields as maps to the structure sheaf. -/
variable {M : X.Modules} (f : M ⟶ unitLine X)

/-- Interpret a map to the structure sheaf as a global field. -/
def asField : unitLine X ⟶ functional M :=
  curry ((ρ_ M).hom ≫ f)

def atGerm (x : X) (t : M.presheaf.stalk x) : X.presheaf.stalk x :=
  (unitStalkLinearEquiv x).symm (f.stalkₗ x t)

theorem asField_value [M.IsFinitePresentation] (x : X) (t : M.presheaf.stalk x) :
    dualAt M x ((asField f).stalkₗ x (unitStalkLinearEquiv x 1)) t =
      atGerm f x t := by
  obtain ⟨U,h,z,rfl⟩ := M.presheaf.exists_germ_eq t
  have u : unitStalkLinearEquiv x 1 =
      (unitLine X).presheaf.germ U x h (1 : Γ(X,U)) := by
    exact (unitStalkLinearEquiv x).eq_symm_apply.mp
      ((unitStalkLinearEquiv_symm_germ x U h 1).trans (map_one _)).symm
  have s := (congrArg ((asField f).stalkₗ x) u).trans
    ((asField f).stalkₗ_germ U x h (1 : Γ(X,U)))
  have g : NormalDirections.Tangent.value M ((asField f).app U (1 : Γ(X,U))) z =
      f.app U z := by
    refine (value_curry M ((ρ_ M).hom ≫ f) U (1 : Γ(X,U)) z).trans ?_
    exact congrArg (f.app U) ((rightUnitor_hom_app_tmulRight M (1 : Γ(X,U)) z).trans
      (one_smul _ _))
  rw [s,dualAt_germ,g]
  refine (unitStalkLinearEquiv_symm_germ x U h (f.app U z)).symm.trans ?_
  exact congrArg (unitStalkLinearEquiv x).symm (f.stalkₗ_germ U x h z).symm

theorem atGerm_sum {ι : Type*} [Fintype ι] (F : ι → (M ⟶ unitLine X))
    (x : X) (t : M.presheaf.stalk x) :
    atGerm (∑ i, F i) x t = ∑ i, atGerm (F i) x t := by
  let b : (M ⟶ unitLine X) →+ X.presheaf.stalk x :=
    { toFun := fun g => atGerm g x t
      map_zero' := by simp only [atGerm,Hom.stalkₗ_zero,LinearMap.zero_apply,map_zero]
      map_add' := by
        intro g h
        simp only [atGerm,Hom.stalkₗ_add,LinearMap.add_apply,map_add] }
  exact map_sum b F _
end

section
/-! Paper I, Proposition 2.6. Evaluation of restricted and scaled fields. -/
variable {M : Y.Modules} (g : X ⟶ Y) (f : M ⟶ unitLine Y)

def backField : (Scheme.Modules.pullback g).obj M ⟶ unitLine X :=
  (Scheme.Modules.pullback g).map f ≫ (pullbackObjUnitIso g).hom

theorem atGerm_back (x : X) (z : M.presheaf.stalk (g x)) :
    atGerm (backField g f) x (pullGerm g x M z) = g.stalkMap x (atGerm f (g x) z) := by
  obtain ⟨U,h,a,rfl⟩ := M.presheaf.exists_germ_eq z
  have l : (backField g f).app (g ⁻¹ᵁ U) (g.pullbackSections M U a) =
      g.app U (f.app U a) := by
    refine (congrArg ((pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U))
      (g.pullbackSections_naturality M U f a)).trans ?_
    exact g.pullbackObjUnitIso_hom_app_pullbackSections U (f.app U a)
  unfold atGerm
  rw [pullGerm_section,Hom.stalkₗ_germ]
  refine (congrArg (unitStalkLinearEquiv x).symm ((backField g f).stalkₗ_germ
    (g ⁻¹ᵁ U) x h (g.pullbackSections M U a))).trans ?_
  refine (unitStalkLinearEquiv_symm_germ x (g ⁻¹ᵁ U) h _).trans ?_
  refine (congrArg (X.presheaf.germ (g ⁻¹ᵁ U) x h) l).trans ?_
  refine (g.germ_stalkMap_apply U x h (f.app U a)).symm.trans ?_
  exact congrArg (g.stalkMap x) (unitStalkLinearEquiv_symm_germ (g x) U h (f.app U a)).symm

variable (K : Type u) [Field K] [Y.Over (Spec (.of K))]

def scaleField (c : K) : M ⟶ unitLine Y :=
  f ≫ globalSectionsSmul (unitLine Y) (baseRingToGlobalSections K Y c)

theorem atGerm_scale (c : K) (y : Y) (z : M.presheaf.stalk y) :
    atGerm (scaleField f K c) y z = algebraMap K (Y.presheaf.stalk y) c * atGerm f y z := by
  obtain ⟨U,h,a,rfl⟩ := M.presheaf.exists_germ_eq z
  unfold atGerm
  rw [Hom.stalkₗ_germ,Hom.stalkₗ_germ]
  refine (unitStalkLinearEquiv_symm_germ y U h ((scaleField f K c).app U a)).trans ?_
  let r := baseRingToGlobalSections K Y c
  let d : Γ(Y,U) := f.app U a
  change Y.presheaf.germ U y h (Y.presheaf.map U.leTop.op r * d) = _
  rw [map_mul,Scheme.algebraMap_stalk_eq_baseRingToStalk,Scheme.baseRingToStalk_apply]
  exact congrArg₂ (· * ·) (Y.presheaf.germ_res_apply U.leTop y h r)
    (unitStalkLinearEquiv_symm_germ y U h (f.app U a)).symm
end

section
/-! Paper I, Proposition 2.6. Evaluating a vector field on a translated coordinate. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))]
  (f : Y.relativeDifferentials K ⟶ unitLine Y) (y : Y)

/-- A constant shift of an affine coordinate does not affect its
pairing with the vector field. -/
theorem d_translate (u : Y.presheaf.stalk y) (c : K) :
    infinitesimal y K (u - algebraMap K (Y.presheaf.stalk y) c) =
      infinitesimal y K u := by
  unfold infinitesimal
  rw [map_sub,Derivation.map_algebraMap,sub_zero]

theorem atGerm_d (U : Y.Opens) (h : y ∈ U) (u : Γ(Y,U)) :
    atGerm f y (infinitesimal y K (Y.presheaf.germ U y h u)) =
      Y.presheaf.germ U y h (f.app U (exteriorD K Y u)) := by
  unfold atGerm
  rw [infinitesimal_germ]
  refine (congrArg (unitStalkLinearEquiv y).symm
    (f.stalkₗ_germ U y h ((Y.universalDerivation K).d u))).trans ?_
  exact unitStalkLinearEquiv_symm_germ y U h _

def fieldOutput (U : Y.Opens) (u : Γ(Y,U)) : Γ(Y,U) :=
  f.app U (exteriorD K Y u)

theorem atGerm_of_output (U : Y.Opens) (h : y ∈ U) (u r : Γ(Y,U))
    (e : fieldOutput K f U u = r) :
    atGerm f y (infinitesimal y K (Y.presheaf.germ U y h u)) =
      Y.presheaf.germ U y h r :=
  (atGerm_d K f y U h u).trans (congrArg (Y.presheaf.germ U y h) e)
end

end
end EPI.Incidence.PlaneMotion
