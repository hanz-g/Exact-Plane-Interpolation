import EPIPaperICommonMotionParameterForms094

/-! I 2.6. Normalization of an actual tangent vector and the moving incidence equation. -/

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
open EPI.ExtRow
open EPI.Incidence.NormalDirections.Nested
variable {Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Semilinearity on pulled stalks. -/
variable (j : X ⟶ Z) (x : X) (M : Z.Modules)

/-- Pullback of a stalk vector as an additive morphism. -/
def pullAdd : M.presheaf.stalk (j x) →+ ((Scheme.Modules.pullback j).obj M).presheaf.stalk x :=
  (((Scheme.Modules.pullback j).obj M).presheaf.stalkPushforward AddCommGrpCat j.base x).hom.comp
    (((pullbackPushforwardAdjunction j).unit.app M).stalkₗ (j x)).toAddMonoidHom

theorem pullGerm_smul (r : Z.presheaf.stalk (j x)) (s : M.presheaf.stalk (j x)) :
    pullGerm j x M (r • s) = j.stalkMap x r • pullGerm j x M s := by
  obtain ⟨U,h,u,v,hu,rfl⟩ := pair_representatives (unitLine Z) M (j x)
    (unitStalkLinearEquiv _ r) s
  have e : Z.presheaf.germ U (j x) h u = r :=
    (unitStalkLinearEquiv_symm_germ (j x) U h u).symm.trans
      ((congrArg (unitStalkLinearEquiv (j x)).symm hu).trans
        ((unitStalkLinearEquiv (j x)).symm_apply_apply r))
  change Γ(Z,U) at u
  subst r
  refine (congrArg (pullGerm j x M) (germ_smul M (j x) U h u v).symm).trans ?_
  refine (pullGerm_section j x M U h ((u : Γ(Z,U)) • v)).trans ?_
  erw [pullGerm_section,j.germ_stalkMap_apply]
  refine (congrArg _ (map_smulₛₗ (j.pullbackSections M U) u v)).trans ?_
  exact germ_smul ((Scheme.Modules.pullback j).obj M) x (j ⁻¹ᵁ U) h
    (j.app U u) (j.pullbackSections M U v)
end

section
/-! Paper I, Proposition 2.6. The Leibniz rule on the infinitesimal total space. -/
variable (K : Type u) [Field K]
  [Z.Over (Spec (.of K))] (j : X ⟶ Z) (x : X)
  (u : Module.Dual (X.presheaf.stalk x) ((baseForms K j).presheaf.stalk x))

def speed : Z.presheaf.stalk (j x) →+ X.presheaf.stalk x :=
  u.toAddMonoidHom.comp ((pullAdd j x (Z.relativeDifferentials K)).comp
    ((Z.relativeDifferentialsStalkEquiv K (j x)).symm.toAddMonoidHom.comp
      (KaehlerDifferential.D K _).toLinearMap.toAddMonoidHom))

theorem speed_apply (w : Z.presheaf.stalk (j x)) :
    speed K j x u w = u (downForm K j x w) := rfl

theorem speed_product (a b : Z.presheaf.stalk (j x)) :
    speed K j x u (a*b) =
      j.stalkMap x a * speed K j x u b + j.stalkMap x b * speed K j x u a := by
  rw [speed_apply,speed_apply,speed_apply]
  unfold downForm
  rw [d_mul]
  have h (v w : (Z.relativeDifferentials K).presheaf.stalk (j x)) :
      pullGerm j x (Z.relativeDifferentials K) (v + w) =
      pullGerm j x (Z.relativeDifferentials K) v + pullGerm j x (Z.relativeDifferentials K) w :=
    map_add (pullAdd j x (Z.relativeDifferentials K)) v w
  rw [h,pullGerm_smul,pullGerm_smul,map_add,_root_.map_smul,_root_.map_smul,
    smul_eq_mul,smul_eq_mul]
end

section
/-! Paper I, Proposition 2.6. Translation of a moving centre and the normalized parameter. -/
variable (K : Type u) [Field K]
  [Z.Over (Spec (.of K))] (j : X ⟶ Z) (x : X)
  (u : Module.Dual (X.presheaf.stalk x) ((baseForms K j).presheaf.stalk x))

/-- Differentiate the incidence relation after subtracting the
translation of the centre. The two coefficients need only have
the prescribed restrictions to the fibre. -/
theorem speed_relation (s w t e a b : Z.presheaf.stalk (j x))
    (zero : j.stalkMap x e = 0) (one : speed K j x u e = 1)
    (h : w - b*e = t * (s - a*e)) :
    speed K j x u w - j.stalkMap x b =
      j.stalkMap x t * (speed K j x u s - j.stalkMap x a) +
        j.stalkMap x s * speed K j x u t := by
  have H := congrArg (speed K j x u) h
  rw [map_sub,speed_product,speed_product,map_sub,speed_product] at H
  simpa only [zero,one,map_sub,map_mul,mul_zero,sub_zero,zero_mul,mul_one,add_zero] using H

variable [X.Over (Spec (.of K))] [j.IsOver (Spec (.of K))]
  [IsClosedImmersion j] [Smooth (X ↘ Spec (.of K))]
  (t : Parameter j) [(surface K j t).E.IsFinitePresentation]
  (e : Γ(Z,⊤)) (a : Induced j e t)

include a in
theorem speed_parameter (v : (ksExtension K (surface K j t)).E.presheaf.stalk x)
    (hv : (ksExtension K (surface K j t)).p.stalkₗ x v = unitStalkLinearEquiv x 1) :
    speed K j x (dualAt (surface K j t).E x v) (scalarGerm (j x) e) = 1 := by
  refine (congrArg (dualAt (surface K j t).E x v)
    (parameter_value j t e a K x).symm).trans ?_
  refine (dual_unit_stalk (surface K j t) x v).symm.trans ?_
  exact (congrArg (unitStalkLinearEquiv x).symm hv).trans
    ((unitStalkLinearEquiv x).symm_apply_apply 1)
end

end
end EPI.Incidence.PlaneMotion
