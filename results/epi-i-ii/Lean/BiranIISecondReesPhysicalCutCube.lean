import Mathlib.AlgebraicGeometry.Pullbacks

/-! Pasting through a fixed physical closed-fiber cube.  This records
both projections of the induced arrow, so the exact chart over the cut
cannot be replaced by a different model. -/
namespace BiranII.SecondReesPhysicalCutCube
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u

theorem physical_cut_chart_cube
    {P₀ P B₀ B G₀ G F X : Scheme.{u}}
    (f : P₀ ⟶ P) (proj₀ : P₀ ⟶ B₀) (proj : P ⟶ B) (q : B₀ ⟶ B)
    (j : P ⟶ G) (inc : B ⟶ X) (b : G ⟶ X)
    (j₀ : B₀ ⟶ F) (cut : F ⟶ X) (g : G₀ ⟶ G) (b₀ : G₀ ⟶ F)
    (Hlocal : IsPullback f proj₀ proj q)
    (Htotal : IsPullback proj j inc b)
    (Hsub : IsPullback j₀ q cut inc)
    (Hbase : IsPullback g b₀ b cut) :
    ∃ ι₀ : P₀ ⟶ G₀,
      ι₀ ≫ g = f ≫ j ∧ ι₀ ≫ b₀ = proj₀ ≫ j₀ ∧
      IsPullback f ι₀ j g ∧ IsPullback proj₀ ι₀ j₀ b₀ := by
  have Houter : IsPullback f (proj₀ ≫ j₀) (j ≫ b) cut := by
    rw [← Htotal.w]
    exact Hlocal.paste_vert Hsub.flip
  let ι₀ : P₀ ⟶ G₀ := Hbase.lift (f ≫ j) (proj₀ ≫ j₀) Houter.w
  have hG : ι₀ ≫ g = f ≫ j := Hbase.lift_fst _ _ _
  have hF : ι₀ ≫ b₀ = proj₀ ≫ j₀ := Hbase.lift_snd _ _ _
  have Hbig : IsPullback f (ι₀ ≫ b₀) (j ≫ b) cut := hF.symm ▸ Houter
  have Hcmp : IsPullback f ι₀ j g := Hbig.of_bot hG.symm Hbase
  refine ⟨ι₀, hG, hF, Hcmp, ?_⟩
  have Hok : IsPullback proj₀ (f ≫ j) (q ≫ inc) b := Hlocal.flip.paste_vert Htotal
  let c (s : PullbackCone j₀ b₀) : s.fst ≫ (q ≫ inc) = (s.snd ≫ g) ≫ b := by
    calc
      s.fst ≫ (q ≫ inc) = s.fst ≫ (j₀ ≫ cut) :=
        congrArg (fun a : B₀ ⟶ X => s.fst ≫ a) Hsub.w.symm
      _ = (s.fst ≫ j₀) ≫ cut := (Category.assoc _ _ _).symm
      _ = (s.snd ≫ b₀) ≫ cut := congrArg (fun a : s.pt ⟶ F => a ≫ cut) s.condition
      _ = s.snd ≫ (b₀ ≫ cut) := Category.assoc _ _ _
      _ = s.snd ≫ (g ≫ b) := congrArg (fun a : G₀ ⟶ X => s.snd ≫ a) Hbase.w.symm
      _ = (s.snd ≫ g) ≫ b := (Category.assoc _ _ _).symm
  let d (s : PullbackCone j₀ b₀) : s.pt ⟶ P₀ :=
    Hok.lift s.fst (s.snd ≫ g) (c s)
  refine IsPullback.of_isLimit' ⟨hF.symm⟩ (PullbackCone.IsLimit.mk _ d ?_ ?_ ?_)
  · intro s
    exact Hok.lift_fst s.fst (s.snd ≫ g) (c s)
  · intro s
    apply Hbase.hom_ext
    · rw [Category.assoc, hG]
      exact Hok.lift_snd s.fst (s.snd ≫ g) (c s)
    · rw [Category.assoc, hF, ← Category.assoc, show d s ≫ proj₀ = s.fst from
        Hok.lift_fst s.fst (s.snd ≫ g) (c s)]
      exact s.condition
  · intro s m hm₁ hm₂
    apply Hok.hom_ext
    · exact hm₁.trans (Hok.lift_fst s.fst (s.snd ≫ g) (c s)).symm
    · calc
        m ≫ (f ≫ j) = (m ≫ ι₀) ≫ g :=
          (congrArg (fun a : P₀ ⟶ G => m ≫ a) hG.symm).trans (Category.assoc _ _ _).symm
        _ = s.snd ≫ g := congrArg (fun a : s.pt ⟶ G₀ => a ≫ g) hm₂
        _ = d s ≫ (f ≫ j) := (Hok.lift_snd s.fst (s.snd ≫ g) (c s)).symm

end
end BiranII.SecondReesPhysicalCutCube
