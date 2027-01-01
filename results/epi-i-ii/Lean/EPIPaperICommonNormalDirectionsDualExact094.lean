import EPIPaperICommonNormalDirectionsDualCoordinates094

/-! I, 2.6. Dualizing a cotangent extension, including surjectivity on every stalk. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.Coble.NormalPencil
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open CategoryTheory.Limits

section
/-! Paper I, Proposition 2.6. Exactness of the dual row before checking local splittings. -/
variable {B T : X.Modules} (P : ExtRow (𝟙_ X.Modules) B)

abbrev dualInput : functional B ⟶ functional P.E :=
  (pre P.p).app (𝟙_ X.Modules)

theorem dual_input_mono : Mono (dualInput P) := by
  constructor
  intro W a b e
  have he : uncurry (a ≫ dualInput P) = uncurry (b ≫ dualInput P) := congrArg uncurry e
  unfold dualInput at he
  rw [uncurry_pre_app,uncurry_pre_app] at he
  have := quotient_epi P W
  exact uncurry_injective ((cancel_epi _).mp he)

theorem dual_input_zero : dualInput P ≫ dualArrow P = 0 := by
  rw [← curry_uncurry (dualInput P), dualArrow_eq, atUnit]
  have h : uncurry (dualInput P) = P.p ▷ functional B ≫ evaluate B := by
    have q := uncurry_pre_app (𝟙_ X.Modules) (𝟙 (functional B)) P.p
    rw [Category.id_comp,uncurry_eq,uncurry_eq,MonoidalCategory.whiskerLeft_id, Category.id_comp] at q
    exact q
  rw [h,← Category.assoc (P.i ▷ _),← comp_whiskerRight,P.w]
  simp

theorem dual_lift (k : T ⟶ functional P.E) (hk : k ≫ dualArrow P = 0) :
    ∃ l : T ⟶ functional B, l ≫ dualInput P = k := by
  have u := P.short.exact.map_of_epi_of_preservesCokernel (tensorRight T)
    P.short.epi_g inferInstance
  have : Epi (P.sc.map (tensorRight T)).g := quotient_epi P T
  have e : atUnit P (uncurry k) = 0 := by
    rw [← dualArrow_eq,curry_uncurry,hk]
  have v : P.i ▷ T ≫ uncurry k = 0 := by
    rw [← atUnit_eq, e, Coble.NormalPencil.act_unit, comp_zero]
  obtain ⟨g,s⟩ := u.desc' _ v
  refine ⟨curry g,uncurry_injective ?_⟩
  unfold dualInput
  rw [uncurry_pre_app,uncurry_curry]
  exact s
end

section
/-! Paper I, Proposition 2.6. Evaluation of a functional on the subline, on all opens and all stalks. -/
variable {B : X.Modules} (P : ExtRow (𝟙_ X.Modules) B)

theorem dual_unit_value (U : X.Opens) (φ : Γ(functional P.E,U)) :
    (dualArrow P).app U φ = value P.E φ (P.i.app U (1 : Γ(X,U))) := by
  let z := tmulRight (𝟙_ X.Modules) φ (1 : Γ(X,U))
  have h : (λ_ (functional P.E)).hom ≫ dualArrow P =
      (P.i ▷ functional P.E) ≫ evaluate P.E := by
    unfold dualArrow atUnit
    rw [Iso.hom_inv_id_assoc]
    rfl
  have f := ConcreteCategory.congr_hom (congrArg (fun t => t.app U) h) z
  change (dualArrow P).app U ((λ_ (functional P.E)).hom.app U z) =
    (evaluate P.E).app U ((P.i ▷ functional P.E).app U z) at f
  have a : (λ_ (functional P.E)).hom.app U z = φ :=
    (leftUnitor_hom_app_tmulRight (1 : Γ(X,U)) φ).trans (one_smul _ _)
  exact (congrArg ((dualArrow P).app U).hom a.symm).trans
    (f.trans (congrArg ((evaluate P.E).app U).hom
      (whiskerRight_app_tmulRight (𝟙_ X.Modules) P.i φ (1 : Γ(X,U)))))

theorem dual_unit_stalk [P.E.IsFinitePresentation] (x : X)
    (v : (functional P.E).presheaf.stalk x) :
    (unitStalkLinearEquiv x).symm ((dualArrow P).stalkₗ x v) =
      dualAt P.E x v (P.i.stalkₗ x (unitStalkLinearEquiv x 1)) := by
  obtain ⟨U,h,φ,rfl⟩ := (functional P.E).presheaf.exists_germ_eq v
  have a : unitStalkLinearEquiv x 1 =
      (𝟙_ X.Modules).presheaf.germ U x h (1 : Γ(X,U)) := by
    exact (unitStalkLinearEquiv x).eq_symm_apply.mp
      ((unitStalkLinearEquiv_symm_germ x U h 1).trans (map_one _)).symm
  have k := (congrArg (P.i.stalkₗ x) a).trans (P.i.stalkₗ_germ U x h (1 : Γ(X,U)))
  refine (congrArg (unitStalkLinearEquiv x).symm ((dualArrow P).stalkₗ_germ U x h φ)).trans ?_
  refine (unitStalkLinearEquiv_symm_germ x U h ((dualArrow P).app U φ)).trans ?_
  refine (congrArg (X.presheaf.germ U x h) (dual_unit_value P U φ)).trans ?_
  refine (dualAt_germ P.E x U h φ (P.i.app U (1 : Γ(X,U)))).symm.trans ?_
  exact congrArg (dualAt P.E x _) k.symm
end

section
/-! Paper I, Proposition 2.6. Dualize an actual tangent extension over a locally projective quotient. -/
variable {B : X.Modules} (P : ExtRow (𝟙_ X.Modules) B)
  [P.E.IsFinitePresentation]
  [∀ x : X, Module.Projective (X.presheaf.stalk x) (B.presheaf.stalk x)]

theorem dual_arrow_epi : Epi (dualArrow P) := by
  apply epi_of_stalk
  intro x y
  have : Mono P.i := P.short.mono_f
  have : Epi P.p := P.short.epi_g
  have hi := P.i.stalkₗ_injective_of_mono x
  have hp := P.p.stalkₗ_surjective_of_epi x
  have h : Function.Exact (P.i.stalkₗ x) (P.p.stalkₗ x) :=
    exact_stalkₗ_of_exact P.short.exact x
  obtain ⟨r,hr⟩ := ((h.split_tfae hi hp).out 1 2).mp
    (Module.projective_lifting_property (P.p.stalkₗ x) LinearMap.id hp)
  let a : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] (𝟙_ X.Modules).presheaf.stalk x :=
    unitStalkLinearEquiv x
  let f := a.symm.toLinearMap.comp r
  let c := a.symm y
  obtain ⟨v,hv⟩ := (dualAt P.E x).surjective (c • f)
  refine ⟨v, a.symm.injective ((dual_unit_stalk P x v).trans ?_)⟩
  have t : r (P.i.stalkₗ x (a 1)) = a 1 := LinearMap.congr_fun hr (a 1)
  rw [hv]
  change c * a.symm (r (P.i.stalkₗ x (a 1))) = c
  rw [t,a.symm_apply_apply,mul_one]

theorem dual_short :
    (ShortComplex.mk (dualInput P) (dualArrow P) (dual_input_zero P)).ShortExact := by
  have hm := dual_input_mono P
  have he := dual_arrow_epi P
  refine { exact := ShortComplex.exact_of_f_is_kernel _ ?_, mono_f := hm, epi_g := he }
  exact KernelFork.IsLimit.ofι' (dualInput P) (dual_input_zero P)
    (fun k h => ⟨Classical.choose (dual_lift P k h),Classical.choose_spec (dual_lift P k h)⟩)

/-- Dual of the differential extension of a first-order deformation. -/
def tangentExtension : ExtRow (functional B) (unitLine X) :=
  ⟨functional P.E,dualInput P,dualArrow P,dual_input_zero P,dual_short P⟩
end

end
end EPI.Incidence.NormalDirections.Tangent
