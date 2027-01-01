import BiranIIOriginalSecondRelativeReesPhysicalCut

/-! A vertical label already contained in the first closed cut has
the same schematic inverse image in the actual second model as its
pullback through the physical second cut. Both projections are retained. -/
namespace BiranII.SecondVerticalLabelCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSecondRelativeReesPhysicalCut
set_option autoImplicit false
noncomputable section
universe u

theorem actual_second_vertical_label_comparison
    {G X F : Scheme.{u}} (b : G ⟶ X) (f : F ⟶ X) [IsClosedImmersion f]
    (L : SecondPhysicalCut b f) (J : X.IdealSheafData) (hJ : f.ker ≤ J) :
    ∃ j : J.subscheme ⟶ F, j ≫ f = J.subschemeι ∧
      ∃ e : (J.comap b).subscheme ≅ pullback L.toFirstZero j,
        e.hom ≫ (pullback.fst L.toFirstZero j ≫ L.toTotal) = (J.comap b).subschemeι ∧
        e.hom ≫ pullback.snd L.toFirstZero j = (J.comapIso b).hom ≫ pullback.snd b J.subschemeι := by
  let j : J.subscheme ⟶ F := IsClosedImmersion.lift f J.subschemeι
    (hJ.trans J.ker_subschemeι.ge)
  have hj : j ≫ f = J.subschemeι := IsClosedImmersion.lift_fac _ _ _
  let P : Scheme.{u} := pullback L.toFirstZero j
  let l : P ⟶ L.obj := pullback.fst L.toFirstZero j
  let d : P ⟶ J.subscheme := pullback.snd L.toFirstZero j
  let p : P ⟶ G := l ≫ L.toTotal
  have H₀ : IsPullback l d L.toFirstZero j := IsPullback.of_hasPullback L.toFirstZero j
  have H : IsPullback p d b J.subschemeι := by
    change IsPullback (l ≫ L.toTotal) d b J.subschemeι
    rw [← hj]
    exact H₀.paste_horiz L.cartesian
  let U := pullback b J.subschemeι
  let a : P ≅ U := H.isoPullback
  let e : (J.comap b).subscheme ≅ P := (J.comapIso b) ≪≫ a.symm
  have hpf : a.hom ≫ pullback.fst b J.subschemeι = p := H.isoPullback_hom_fst
  have hps : a.hom ≫ pullback.snd b J.subschemeι = d := H.isoPullback_hom_snd
  have h₁ : a.inv ≫ p = pullback.fst b J.subschemeι :=
    (congrArg (a.inv ≫ ·) hpf.symm).trans (a.inv_hom_id_assoc _)
  have h₂ : a.inv ≫ d = pullback.snd b J.subschemeι :=
    (congrArg (a.inv ≫ ·) hps.symm).trans (a.inv_hom_id_assoc _)
  exact ⟨j, hj, e,
    (Category.assoc _ _ _).trans ((congrArg ((J.comapIso b).hom ≫ ·) h₁).trans
      (J.comapIso_hom_fst b)),
    (Category.assoc _ _ _).trans (congrArg ((J.comapIso b).hom ≫ ·) h₂)⟩

end
end BiranII.SecondVerticalLabelCore
