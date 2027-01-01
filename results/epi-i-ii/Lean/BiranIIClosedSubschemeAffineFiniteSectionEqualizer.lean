import BiranIIClosedSubschemeAffineSectionCRT
import BiranIIClosedSubschemeRestrictionComposition

/-! Actual simultaneous finite closed-section equalizer on an ambient affine.
Uses the original appLE restriction arrows for all labelled scheme pieces.
The statement is not a global cohomology comparison. -/
namespace BiranII.ClosedSubschemeAffineFiniteSectionEqualizer
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.ClosedSubschemeAffineSectionEqualizer BiranII.ClosedSubschemeAffineSectionCRT
open BiranII.ClosedSubschemeRestrictionComposition
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

private theorem family_injective_of_eq_iInf
    {X : Scheme.{u}} {ι : Type w} [Finite ι] {P : X.IdealSheafData}
    (Q : ι → X.IdealSheafData) (h : Pairwise (fun i j => Q i ⊔ Q j = ⊤))
    (e : P = ⨅ i, Q i) (U : X.affineOpens) :
    Function.Injective (fun z : ClosedSections P U => fun i : ι =>
      closedNativeRestriction (e.le.trans (iInf_le Q i)) U z) := by
  subst P
  exact (actual_disjoint_closed_pieces_affine_sections Q h U).1

theorem actual_closed_finite_union_affine_section_equalizer
    {X : Scheme.{u}} {ι : Type w} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (U : X.affineOpens) :
    let D := ⨅ i, J i
    let a : ClosedSections (I ⊓ D) U ⟶ ClosedSections I U :=
      closedNativeRestriction (show I ⊓ D ≤ I from inf_le_left) U
    let b (i : ι) : ClosedSections (I ⊓ D) U ⟶ ClosedSections (J i) U :=
      closedNativeRestriction ((show I ⊓ D ≤ D from inf_le_right).trans (iInf_le J i)) U
    let c (i : ι) : ClosedSections I U ⟶ ClosedSections (I ⊔ J i) U :=
      closedNativeRestriction (show I ≤ I ⊔ J i from le_sup_left) U
    let d (i : ι) : ClosedSections (J i) U ⟶ ClosedSections (I ⊔ J i) U :=
      closedNativeRestriction (show J i ≤ I ⊔ J i from le_sup_right) U
    Function.Injective (fun z => (a z,fun i => b i z)) ∧
      ∀ (x : ClosedSections I U) (y : ∀ i : ι, ClosedSections (J i) U),
        (∀ i, c i x = d i (y i)) ↔
          ∃ z : ClosedSections (I ⊓ D) U, a z = x ∧ ∀ i, b i z = y i := by
  intro D a b c d
  let ab₂ : ClosedSections (I ⊓ D) U ⟶ ClosedSections D U :=
    closedNativeRestriction (show I ⊓ D ≤ D from inf_le_right) U
  let c₂ : ClosedSections I U ⟶ ClosedSections (I ⊔ D) U :=
    closedNativeRestriction (show I ≤ I ⊔ D from le_sup_left) U
  let d₂ : ClosedSections D U ⟶ ClosedSections (I ⊔ D) U :=
    closedNativeRestriction (show D ≤ I ⊔ D from le_sup_right) U
  let C (i : ι) : ClosedSections D U ⟶ ClosedSections (J i) U :=
    closedNativeRestriction (iInf_le J i) U
  let P (i : ι) : X.IdealSheafData := I ⊔ J i
  have hCut := actual_closed_sup_disjoint_finite_iInf I J h
  have hP : Pairwise (fun i j => P i ⊔ P j = ⊤) := by
    intro i j hij
    apply top_unique
    rw [← h hij]
    exact sup_le_sup
      ((show J i ≤ P i from le_sup_right))
      ((show J j ≤ P j from le_sup_right))
  let E (i : ι) : ClosedSections (I ⊔ D) U ⟶ ClosedSections (P i) U :=
    closedNativeRestriction (hCut.le.trans (iInf_le P i)) U
  have hE : Function.Injective (fun z => fun i => E i z) :=
    family_injective_of_eq_iInf P hP hCut U
  have hC : Function.Bijective (fun z => fun i => C i z) :=
    actual_disjoint_closed_pieces_affine_sections J h U
  have hb (z : ClosedSections (I ⊓ D) U) (i : ι) : C i (ab₂ z) = b i z :=
    ConcreteCategory.congr_hom (actual_closedNativeRestriction_comp
      (show I ⊓ D ≤ D from inf_le_right) (iInf_le J i) U) z
  have hc (x : ClosedSections I U) (i : ι) : E i (c₂ x) = c i x :=
    ConcreteCategory.congr_hom (actual_closedNativeRestriction_comp
      (show I ≤ I ⊔ D from le_sup_left) (hCut.le.trans (iInf_le P i)) U) x
  have hd (y : ClosedSections D U) (i : ι) : E i (d₂ y) = d i (C i y) := by
    have h₁ := ConcreteCategory.congr_hom (actual_closedNativeRestriction_comp
      (show D ≤ I ⊔ D from le_sup_right) (hCut.le.trans (iInf_le P i)) U) y
    have h₂ := ConcreteCategory.congr_hom (actual_closedNativeRestriction_comp
      (iInf_le J i) (show J i ≤ P i from le_sup_right) U) y
    exact h₁.trans h₂.symm
  have H := actual_closed_subschemes_affine_section_equalizer I D U
  constructor
  · intro z z' hz
    apply H.1
    let T := ClosedSections I U × (∀ i : ι, ClosedSections (J i) U)
    have h_a : a z = a z' := congrArg (fun s : T => s.1) hz
    have h_b (i : ι) : b i z = b i z' := congrArg (fun s : T => s.2 i) hz
    refine Prod.ext h_a (hC.1 (funext fun i => ?_))
    exact (hb z i).trans ((h_b i).trans (hb z' i).symm)
  · intro x y
    constructor
    · intro hxy
      obtain ⟨y₂,hy₂⟩ := hC.2 y
      have he : c₂ x = d₂ y₂ := hE (funext fun i =>
        (hc x i).trans ((hxy i).trans
          ((congrArg (fun z : ClosedSections (J i) U => d i z) (congrFun hy₂ i).symm).trans
            (hd y₂ i).symm)))
      obtain ⟨z,hAz,hBz⟩ := (H.2 x y₂).mp he
      exact ⟨z,hAz,fun i => (hb z i).symm.trans
        ((congrArg (fun s : ClosedSections D U => C i s) hBz).trans (congrFun hy₂ i))⟩
    · rintro ⟨z,hAz,hBz⟩ i
      have he : c₂ x = d₂ (ab₂ z) := (H.2 x (ab₂ z)).mpr ⟨z,hAz,rfl⟩
      exact (hc x i).symm.trans
        ((congrArg (fun w : ClosedSections (I ⊔ D) U => E i w) he).trans
          ((hd (ab₂ z) i).trans
            (congrArg (fun s : ClosedSections (J i) U => d i s) ((hb z i).trans (hBz i)))))

end
end BiranII.ClosedSubschemeAffineFiniteSectionEqualizer
