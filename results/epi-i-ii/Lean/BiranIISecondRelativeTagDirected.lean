import BiranIISecondRelativeTagArrows

/-! Locally directed structure on the already fixed tagged physical cover.
The only two supplied facts are its covering equation and that distinct
marked opens intersect within the verified off-support open. -/
namespace BiranII.SecondRelativeTagDirected
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeTagCover BiranII.SecondRelativeTagArrows
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ν : Type w} (U : ν → X.Opens) (W : X.Opens)
variable (hCover : W ⊔ (⨆ a, U a) = ⊤)
variable (hSep : ∀ a b, a ≠ b → U a ⊓ U b ≤ W)

@[instance_reducible]
def physicalTagCoverLocallyDirected : (tagOpenCover U W hCover).LocallyDirected where
  trans f := tagBaseArrow U W f
  trans_id a := X.homOfLE_rfl (a : FirstCenterTag U W).baseOpen
  trans_comp {a b c} f g := by
    let f' : (a : FirstCenterTag U W) ⟶ (b : FirstCenterTag U W) := f
    let g' : (b : FirstCenterTag U W) ⟶ (c : FirstCenterTag U W) := g
    have ef : @LE.le (FirstCenterTag U W) (inferInstance : LE (FirstCenterTag U W))
        (a : FirstCenterTag U W) (b : FirstCenterTag U W) :=
      @CategoryTheory.leOfHom (FirstCenterTag U W) (inferInstance : Preorder (FirstCenterTag U W))
        (a : FirstCenterTag U W) (b : FirstCenterTag U W) f'
    have eg : @LE.le (FirstCenterTag U W) (inferInstance : LE (FirstCenterTag U W))
        (b : FirstCenterTag U W) (c : FirstCenterTag U W) :=
      @CategoryTheory.leOfHom (FirstCenterTag U W) (inferInstance : Preorder (FirstCenterTag U W))
        (b : FirstCenterTag U W) (c : FirstCenterTag U W) g'
    exact (X.homOfLE_homOfLE (FirstCenterTag.baseOpen_mono ef)
      (FirstCenterTag.baseOpen_mono eg)).symm
  w f := tagBaseArrow_over U W f
  property_trans {a b} f := by
    let f' : (a : FirstCenterTag U W) ⟶ (b : FirstCenterTag U W) := f
    let e := tagBaseArrow U W f'
    have he : e ≫ (b : FirstCenterTag U W).baseOpen.ι =
        (a : FirstCenterTag U W).baseOpen.ι := tagBaseArrow_over U W f'
    let _ : IsOpenImmersion (e ≫ (b : FirstCenterTag U W).baseOpen.ι) :=
      he.symm ▸ (inferInstance : IsOpenImmersion (a : FirstCenterTag U W).baseOpen.ι)
    exact IsOpenImmersion.of_comp e (b : FirstCenterTag U W).baseOpen.ι
  directed := by
    intro a b x
    let a' : FirstCenterTag U W := a
    let b' : FirstCenterTag U W := b
    let f := a'.baseOpen.ι
    let g := b'.baseOpen.ι
    let pf := pullback.fst f g
    let pg := pullback.snd f g
    have hxy : f (pf x) = g (pg x) :=
      (Scheme.Hom.comp_apply pf f x).symm.trans
        ((congrArg (fun z : pullback f g ⟶ X => z x) pullback.condition).trans
          (Scheme.Hom.comp_apply pg g x))
    obtain ⟨c, ha, hb, hc⟩ := FirstCenterTag.common_refinement hSep a' b'
    let ca : c ⟶ a' := CategoryTheory.homOfLE ha
    let cb : c ⟶ b' := CategoryTheory.homOfLE hb
    have hx : f (pf x) ∈ a'.baseOpen := (pf x).property
    have hy : f (pf x) ∈ b'.baseOpen := hxy.symm ▸ (pg x).property
    have hz : f (pf x) ∈ c.baseOpen :=
      (congrArg (fun O : X.Opens => f (pf x) ∈ O) hc).mpr
        (TopologicalSpace.Opens.mem_inf.mpr ⟨hx, hy⟩)
    let z : c.baseOpen.toScheme := ⟨f (pf x), hz⟩
    let l := tagBaseArrow U W ca
    let r := tagBaseArrow U W cb
    have he : l ≫ f = r ≫ g :=
      (tagBaseArrow_over U W ca).trans (tagBaseArrow_over U W cb).symm
    let d : c.baseOpen.toScheme ⟶ pullback f g := pullback.lift l r he
    refine ⟨c, ca, cb, z, ?_⟩
    change d z = x
    let _ : IsOpenImmersion pf := inferInstanceAs (IsOpenImmersion (pullback.fst f g))
    apply pf.injective
    have hfst : d ≫ pf = l := pullback.lift_fst l r he
    have hl : l z = pf x :=
      Subtype.ext (X.homOfLE_apply (FirstCenterTag.baseOpen_mono ca.le) z)
    exact (Scheme.Hom.comp_apply d pf z).symm.trans
      ((congrArg (fun m : c.baseOpen.toScheme ⟶ a'.baseOpen.toScheme => m z) hfst).trans hl)

theorem physicalTagCover_transition_readback {a b : FirstCenterTag U W} (f : a ⟶ b) :
    let _ : (tagOpenCover U W hCover).LocallyDirected :=
      physicalTagCoverLocallyDirected U W hCover hSep
    (tagOpenCover U W hCover).trans f = X.homOfLE (FirstCenterTag.baseOpen_mono f.le) := rfl

end
end BiranII.SecondRelativeTagDirected
