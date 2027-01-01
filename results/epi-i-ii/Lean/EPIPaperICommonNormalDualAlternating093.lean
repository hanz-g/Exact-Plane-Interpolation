import EPIConormalExtensionClass

/-! Paper I, Section 2. The alternating pairing of an extension of a line by the unit via kernel
and cokernel universal properties. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {Y : Scheme.{u}}

section
/-! Test objects and the scalar action for a rank-two extension. -/
variable {U V T W : Y.Modules}

/-- Scalar action of an arbitrary test object, with the parameter on the right. -/
def act (U : Y.Modules) (r : T ⟶ 𝟙_ Y.Modules) : U ⊗ T ⟶ U :=
  U ◁ r ≫ (ρ_ U).hom

theorem act_natural (f : U ⟶ V) (r : T ⟶ 𝟙_ Y.Modules) :
    f ▷ T ≫ act V r = act U r ≫ f := by
  unfold act
  rw [← Category.assoc,← whisker_exchange,Category.assoc,rightUnitor_naturality,Category.assoc]

theorem act_comp (U : Y.Modules) (t : W ⟶ T) (r : T ⟶ 𝟙_ Y.Modules) :
    U ◁ t ≫ act U r = act U (t ≫ r) := by
  rw [act,act,whiskerLeft_comp,Category.assoc]

theorem act_unit (r : T ⟶ 𝟙_ Y.Modules) :
    act (𝟙_ Y.Modules) r = (λ_ T).hom ≫ r := by
  rw [act,← unitors_equal,leftUnitor_naturality]

theorem act_injective (U : Y.Modules) [(tensorLeft U).Faithful] :
    Function.Injective (act (T:=T) U) := by
  intro f g h
  exact (tensorLeft U).map_injective ((cancel_mono (ρ_ U).hom).mp h)
end

section
/-! The alternating pairing by a kernel lift, keeping the quotient map fixed. -/
variable {D T : Y.Modules} (R : ExtRow (𝟙_ Y.Modules) D)

/-- Evaluation at the first arrow of the extension. -/
def atUnit (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules) : T ⟶ 𝟙_ Y.Modules :=
  (λ_ T).inv ≫ R.i ▷ T ≫ h

theorem atUnit_eq (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules) :
    act (𝟙_ Y.Modules) (atUnit R h) = R.i ▷ T ≫ h := by
  rw [act_unit,atUnit,Iso.hom_inv_id_assoc]

/-- The alternating expression in the middle object lies in the kernel
of the second arrow and restricts to the required scalar on the first. -/
theorem alternating_lift (g : D ⊗ T ⟶ R.E) (r : T ⟶ 𝟙_ Y.Modules)
    (e : g ≫ R.p = act D r) :
    ∃ h : R.E ⊗ T ⟶ 𝟙_ Y.Modules,
      h ≫ R.i = act R.E r - R.p ▷ T ≫ g ∧ atUnit R h = r := by
  have m : Mono R.i := R.short.mono_f
  have k : (act R.E r - R.p ▷ T ≫ g) ≫ R.p = 0 := by
    rw [Preadditive.sub_comp,Category.assoc,e,act_natural,sub_self]
  obtain ⟨h,s⟩ := R.short.exact.lift' _ k
  refine ⟨h,s,?_⟩
  apply (cancel_epi (λ_ T).hom).mp
  rw [← act_unit,atUnit_eq,← act_unit]
  apply (cancel_mono R.i).mp
  rw [Category.assoc,s,Preadditive.comp_sub,act_natural,← Category.assoc,
    ← comp_whiskerRight,R.w]
  simp
end

section
/-! Cokernel descent for the inverse of the alternating comparison. -/
variable {D T : Y.Modules} (R : ExtRow (𝟙_ Y.Modules) D)

theorem quotient_epi (T : Y.Modules) : Epi (R.p ▷ T) := by
  have : Epi R.p := R.short.epi_g
  exact inferInstanceAs (Epi ((tensorRight T).map R.p))

/-- Conversely every functional determines an arrow out of the line
quotient. We only use right exactness of tensor with an arbitrary test object. -/
theorem alternating_desc (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules) :
    ∃ g : D ⊗ T ⟶ R.E,
      R.p ▷ T ≫ g = act R.E (atUnit R h) - h ≫ R.i ∧
        g ≫ R.p = act D (atUnit R h) := by
  have u := R.short.exact.map_of_epi_of_preservesCokernel (tensorRight T)
    R.short.epi_g inferInstance
  have j : Epi (R.p ▷ T) := quotient_epi R T
  have k : R.i ▷ T ≫ (act R.E (atUnit R h) - h ≫ R.i) = 0 := by
    rw [Preadditive.comp_sub,act_natural,atUnit_eq,Category.assoc,sub_self]
  have : Epi (R.sc.map (tensorRight T)).g := j
  obtain ⟨g,s⟩ := u.desc' _ k
  change R.p ▷ T ≫ g = act R.E (atUnit R h) - h ≫ R.i at s
  refine ⟨g,s,(cancel_epi (R.p ▷ T)).mp ?_⟩
  rw [← Category.assoc,s,Preadditive.sub_comp,Category.assoc,R.w,comp_zero,sub_zero,act_natural]
end

section
/-! A nondegenerate pairing from the uniqueness in the cokernel property. -/
variable {D T W : Y.Modules} (R : ExtRow (𝟙_ Y.Modules) D)

theorem atUnit_comp (x : W ⟶ T) (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules) :
    atUnit R (R.E ◁ x ≫ h) = x ≫ atUnit R h := by
  unfold atUnit
  rw [← whisker_exchange_assoc,leftUnitor_inv_naturality_assoc]

theorem alternating_comp (g : D ⊗ T ⟶ R.E) (q : T ⟶ 𝟙_ Y.Modules)
    (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules)
    (a : h ≫ R.i = act R.E q - R.p ▷ T ≫ g) (x : W ⟶ T) :
    (R.E ◁ x ≫ h) ≫ R.i = act R.E (x ≫ q) - R.p ▷ W ≫ D ◁ x ≫ g := by
  rw [Category.assoc,a,Preadditive.comp_sub,act_comp,whisker_exchange_assoc]

theorem alternating_injective [(tensorLeft D).Faithful]
    (g : D ⊗ T ≅ R.E) (q : T ⟶ 𝟙_ Y.Modules)
    (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules)
    (a : h ≫ R.i = act R.E q - R.p ▷ T ≫ g.hom)
    (b : atUnit R h = q) :
    Function.Injective (fun x : W ⟶ T => R.E ◁ x ≫ h) := by
  intro x y e
  have u := congrArg (atUnit R) e
  rw [atUnit_comp,atUnit_comp,b] at u
  have v := congrArg (fun k => k ≫ R.i) e
  dsimp only at v
  rw [alternating_comp R _ _ _ a,alternating_comp R _ _ _ a,u] at v
  have j := quotient_epi R W
  exact (tensorLeft D).map_injective ((cancel_mono g.hom).mp
    ((cancel_epi (R.p ▷ W)).mp (sub_right_injective v)))
end

section
/-! Perfectness of the pairing using only invertibility of the line quotient. -/
variable {D T W : Y.Modules} (R : ExtRow (𝟙_ Y.Modules) D)

theorem alternating_surjective [(tensorLeft D).Full] [(tensorLeft D).Faithful]
    (g : D ⊗ T ≅ R.E) (q : T ⟶ 𝟙_ Y.Modules) (e : g.hom ≫ R.p = act D q)
    (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules)
    (a : h ≫ R.i = act R.E q - R.p ▷ T ≫ g.hom) :
    Function.Surjective (fun x : W ⟶ T => R.E ◁ x ≫ h) := by
  intro u
  obtain ⟨k,s,t⟩ := alternating_desc R u
  obtain ⟨x,hx⟩ := (tensorLeft D).map_surjective (X:=W) (Y:=T) (k ≫ g.inv)
  have gx : D ◁ x ≫ g.hom = k := by
    change D ◁ x = k ≫ g.inv at hx
    rw [hx,Category.assoc,g.inv_hom_id,Category.comp_id]
  have xq : x ≫ q = atUnit R u := by
    apply act_injective D
    rw [← act_comp,← e,← Category.assoc,gx,t]
  have m : Mono R.i := R.short.mono_f
  refine ⟨x,(cancel_mono R.i).mp ?_⟩
  change (R.E ◁ x ≫ h) ≫ R.i = _
  rw [alternating_comp R _ _ _ a,xq,gx,s,sub_sub_cancel]
end

section
/-! Represent the actual dual by the twist and identify its quotient by evaluation. -/
variable {D T : Y.Modules} (R : ExtRow (𝟙_ Y.Modules) D)
open MonoidalClosed

/-- The dual of the first arrow, followed by evaluation at the unit. -/
def dualArrow : (ihom R.E).obj (𝟙_ Y.Modules) ⟶ 𝟙_ Y.Modules :=
  atUnit R ((ihom.ev R.E).app _)

theorem dualArrow_eq (h : R.E ⊗ T ⟶ 𝟙_ Y.Modules) :
    curry h ≫ dualArrow R = atUnit R h := by
  rw [dualArrow,← atUnit_comp,← uncurry_eq,uncurry_curry]

theorem alternating_iso [(tensorLeft D).Full] [(tensorLeft D).Faithful]
    (g : D ⊗ T ≅ R.E) (q : T ⟶ 𝟙_ Y.Modules) (e : g.hom ≫ R.p = act D q) :
    ∃ j : T ≅ (ihom R.E).obj (𝟙_ Y.Modules), j.hom ≫ dualArrow R = q ∧
      uncurry j.hom ≫ R.i = act R.E q - R.p ▷ T ≫ g.hom := by
  obtain ⟨h,a,b⟩ := alternating_lift R g.hom q e
  have hg : IsIso (curry h) := by
    apply isIso_of_yoneda_map_bijective
    intro W
    constructor
    · intro x y u
      apply alternating_injective R g q h a b
      exact curry_injective (by rw [curry_natural_left,curry_natural_left]; exact u)
    · intro t
      obtain ⟨x,hx⟩ := alternating_surjective R g q e h a (uncurry t)
      refine ⟨x,?_⟩
      dsimp only at hx
      change x ≫ curry h = t
      rw [← curry_natural_left,hx,curry_uncurry]
  exact ⟨asIso (curry h),(dualArrow_eq R h).trans b, by
    change uncurry (curry h) ≫ R.i = _
    rwa [uncurry_curry]⟩
end

end
end EPI.Incidence.Coble.NormalPencil
