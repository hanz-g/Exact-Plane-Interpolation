import EPIConormalExtensionClass
import EPIPaperICommonNormalDualAlternating093

/-! Paper I, Section 2. Simultaneous duality for all extensions of a line by the unit, fixing the arrows and the sign. -/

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
/-! The line quotient is tensor-invertible. Untwisting is natural on every object. -/
variable {D V : Y.Modules} (d : D ⊗ V ≅ 𝟙_ Y.Modules)

def untwist (M : Y.Modules) : D ⊗ (M ⊗ V) ≅ M :=
  (β_ D (M ⊗ V)) ≪≫
    (tensorRightEquivalenceOfIso d ((β_ V D) ≪≫ d)).counitIso.app M

theorem untwist_natural {M N : Y.Modules} (f : M ⟶ N) :
    (untwist d M).hom ≫ f = D ◁ (f ▷ V) ≫ (untwist d N).hom := by
  let E := tensorRightEquivalenceOfIso d ((β_ V D) ≪≫ d)
  let a : ∀ M : Y.Modules, (M ⊗ V) ⊗ D ⟶ M := fun M => (E.counitIso.app M).hom
  have n : (f ▷ V) ▷ D ≫ a N = a M ≫ f := E.counitIso.hom.naturality f
  change ((β_ D (M ⊗ V)).hom ≫ a M) ≫ f =
    D ◁ (f ▷ V) ≫ (β_ D (N ⊗ V)).hom ≫ a N
  rw [Category.assoc,← n,← BraidedCategory.braiding_naturality_right_assoc]

include d in
theorem tensorLeft_equivalence : (tensorLeft D).IsEquivalence := by
  have : (tensorRight D).IsEquivalence :=
    inferInstanceAs (tensorRightEquivalenceOfIso d ((β_ V D) ≪≫ d)).functor.IsEquivalence
  exact Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight D).symm
end

section
/-! Normalize the scalar relating the two canonical trivializations. -/
variable {D V : Y.Modules} (d : D ⊗ V ≅ 𝟙_ Y.Modules)

/-- The counit and the chosen trivialization can differ by a unit.
Record that unit rather than silently changing the second arrow. -/
theorem unit_adjustment :
    ∃ c : 𝟙_ Y.Modules ≅ 𝟙_ Y.Modules, (untwist d D).hom = act D (d.hom ≫ c.hom) := by
  have := tensorLeft_equivalence d
  let u : D ⊗ 𝟙_ Y.Modules ≅ D ⊗ 𝟙_ Y.Modules :=
    whiskerLeftIso D d.symm ≪≫ untwist d D ≪≫ (ρ_ D).symm
  let c := (tensorLeft D).preimageIso (X:=𝟙_ Y.Modules) (Y:=𝟙_ Y.Modules) u
  have a : D ◁ c.hom = D ◁ d.inv ≫ (untwist d D).hom ≫ (ρ_ D).inv :=
    (tensorLeft D).map_preimage u.hom
  refine ⟨c,?_⟩
  rw [act,whiskerLeft_comp,a,← Category.assoc,← whiskerLeft_comp,
    d.hom_inv_id,whiskerLeft_id,Category.id_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem untwist_quotient (R : ExtRow (𝟙_ Y.Modules) D)
    (c : 𝟙_ Y.Modules ≅ 𝟙_ Y.Modules)
    (hc : (untwist d D).hom = act D (d.hom ≫ c.hom)) :
    (untwist d R.E).hom ≫ R.p = act D ((R.p ▷ V ≫ d.hom) ≫ c.hom) := by
  rw [untwist_natural,hc,act_comp,Category.assoc]
end

section
/-! The normalization of the quotient induces one fixed basis change on the dual line. -/
variable {D V : Y.Modules} (d : D ⊗ V ≅ 𝟙_ Y.Modules)
open MonoidalClosed
variable (R : ExtRow (𝟙_ Y.Modules) D)

theorem dualArrow_scalar (z : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) :
    (ihom R.E).map z ≫ dualArrow R = dualArrow R ≫ z := by
  have a := (ihom.ev R.E).naturality z
  change R.E ◁ (ihom R.E).map z ≫ (ihom.ev R.E).app _ = (ihom.ev R.E).app _ ≫ z at a
  rw [dualArrow,← atUnit_comp,a,atUnit,atUnit,Category.assoc,Category.assoc]

theorem curry_of_iso [(tensorLeft D).Full] [(tensorLeft D).Faithful]
    (t : D ⊗ V ≅ 𝟙_ Y.Modules) : IsIso (curry (-t.hom)) := by
  have mt : IsIso (-t.hom) := ⟨-t.inv,by simp,by simp⟩
  apply isIso_of_yoneda_map_bijective
  intro W
  constructor
  · intro x y e
    apply (tensorLeft D).map_injective
    apply (cancel_mono (-t.hom)).mp
    change D ◁ x ≫ (-t.hom) = D ◁ y ≫ (-t.hom)
    exact curry_injective (by rw [curry_natural_left,curry_natural_left]; exact e)
  · intro u
    obtain ⟨x,hx⟩ := (tensorLeft D).map_surjective (X:=W) (Y:=V)
      (uncurry u ≫ inv (-t.hom))
    change D ◁ x = _ at hx
    refine ⟨x,?_⟩
    change x ≫ curry (-t.hom) = u
    rw [← curry_natural_left,hx,Category.assoc,IsIso.inv_hom_id,Category.comp_id,curry_uncurry]
end

section
/-! Identify the restriction of the alternating form, including its sign. -/
variable {D V : Y.Modules} (d : D ⊗ V ≅ 𝟙_ Y.Modules)
open MonoidalClosed
variable (R : ExtRow (𝟙_ Y.Modules) D)

/-- Restricting the alternating form to the twisted first arrow
gives the negative of evaluation on the second arrow. -/
theorem alternating_subline (q : R.E ⊗ V ⟶ 𝟙_ Y.Modules)
    (q₀ : R.i ▷ V ≫ q = 0) (h : R.E ⊗ (R.E ⊗ V) ⟶ 𝟙_ Y.Modules)
    (a : h ≫ R.i = act R.E q - R.p ▷ (R.E ⊗ V) ≫ (untwist d R.E).hom) :
    R.E ◁ (R.i ▷ V) ≫ h = -(R.p ▷ (𝟙_ Y.Modules ⊗ V) ≫ (untwist d _).hom) := by
  have m : Mono R.i := R.short.mono_f
  apply (cancel_mono R.i).mp
  rw [alternating_comp R _ _ _ a,q₀,← untwist_natural,Preadditive.neg_comp,Category.assoc]
  simp [act]
end

section
/-! The actual dual of every extension with both arrows and a single fixed identification on the left. -/
variable {D V : Y.Modules} (d : D ⊗ V ≅ 𝟙_ Y.Modules)
open MonoidalClosed

/-- One left identification works for the dual sequences of all
extensions. On the right the isomorphism keeps evaluation exactly. -/
theorem dual_from_twist :
    ∃ l : 𝟙_ Y.Modules ⊗ V ≅ (ihom D).obj (𝟙_ Y.Modules),
      ∀ R : ExtRow (𝟙_ Y.Modules) D,
      ∃ j : R.E ⊗ V ≅ (ihom R.E).obj (𝟙_ Y.Modules),
        R.i ▷ V ≫ j.hom = l.hom ≫ (pre R.p).app (𝟙_ Y.Modules) ∧
        j.hom ≫ dualArrow R = R.p ▷ V ≫ d.hom := by
  have := tensorLeft_equivalence d
  obtain ⟨c,hc⟩ := unit_adjustment d
  let t := untwist d (𝟙_ Y.Modules) ≪≫ c.symm
  have := curry_of_iso t
  refine ⟨asIso (curry (-t.hom)),fun R => ?_⟩
  let q := (R.p ▷ V ≫ d.hom) ≫ c.hom
  have z : R.i ▷ V ≫ q = 0 := by
    unfold q
    rw [← Category.assoc,← Category.assoc,← comp_whiskerRight,R.w]
    simp
  obtain ⟨j,k,a⟩ := alternating_iso R (untwist d R.E) q (untwist_quotient d R c hc)
  refine ⟨j ≪≫ (ihom R.E).mapIso c.symm,?_,?_⟩
  · apply uncurry_injective
    rw [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,← Category.assoc,
      uncurry_natural_right,uncurry_natural_left,alternating_subline d R q z _ a,
      uncurry_pre_app,asIso_hom,uncurry_curry]
    rw [Preadditive.neg_comp,Category.assoc,Preadditive.comp_neg]
    rfl
  · rw [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc,dualArrow_scalar,
      ← Category.assoc,k]
    unfold q
    rw [Category.assoc,c.hom_inv_id,Category.comp_id]
end

section
/-! Read the comparison in terms of the sheaf dual of the middle object. -/
variable (D : InvertibleSheaf Y)

/-- The two actual maps of the dual sequence. -/
def dualIn (R : LineExtension.Rows D) : D.obj.dual ⟶ R.E.dual :=
  (MonoidalClosed.pre R.p).app (𝟙_ Y.Modules)

def dualOut (R : LineExtension.Rows D) : R.E.dual ⟶ unitLine Y :=
  dualArrow R

theorem untwisted_dual :
    ∃ l : D.tensorRightDualEquivalence.functor.obj (unitLine Y) ≅ D.obj.dual,
    ∀ R : LineExtension.Rows D, ∃ j : D.tensorRightDualEquivalence.functor.obj R.E ≅ R.E.dual,
      D.tensorRightDualEquivalence.functor.map R.i ≫ j.hom = l.hom ≫ dualIn D R ∧
      j.hom ≫ dualOut D R = D.tensorRightDualEquivalence.functor.map R.p ≫
        (LineExtension.trivialization D).inv :=
  dual_from_twist D.evaluationDualIso
end

end
end EPI.Incidence.Coble.NormalPencil
