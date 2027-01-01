import BiranIISecondRelativeReesFixedDiagram
import BiranIISecondRelativeTagDirected
import Mathlib.AlgebraicGeometry.Restrict

/-! Gluing of the fixed second Rees chart diagram.  The marked component
squares are Cartesian, and the genuine complement arm is the identity. -/
namespace BiranII.SecondRelativeReesFixedGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeTagCover BiranII.SecondRelativeTagArrows
open BiranII.SecondRelativeTagDirected BiranII.SecondRelativeReesFixedDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ν : Type w} {U : ν → X.Opens} {W : X.Opens}
variable (D : ReesChartData U W)

theorem fixedReesProjection_transition_cartesian {a b : FirstCenterTag U W} (f : a ⟶ b) :
    IsPullback ((physicalFixedReesDiagram D).map f) (fixedReesProjection D a)
      (fixedReesProjection D b) (tagBaseArrow U W f) := by
  rcases a with ⟨a | O⟩ <;> rcases b with ⟨b | T⟩
  · have hab : a = b := f.le
    subst b
    let i : FirstCenterTag U W := FirstCenterTag.marked a
    let G : FirstCenterTag U W ⥤ Scheme.{u} := physicalFixedReesDiagram D
    let p : G.obj i ⟶ i.baseOpen.toScheme := fixedReesProjection D i
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    have hm : G.map f = 𝟙 (G.obj i) :=
      (congrArg (fun g : i ⟶ i => G.map g) hf).trans (G.map_id i)
    have he : tagBaseArrow U W (𝟙 i) = 𝟙 i.baseOpen.toScheme := X.homOfLE_rfl i.baseOpen
    have hb : tagBaseArrow U W f = 𝟙 i.baseOpen.toScheme :=
      (congrArg (fun g : i ⟶ i => tagBaseArrow U W g) hf).trans he
    have H : IsPullback (𝟙 (G.obj i)) p p (𝟙 i.baseOpen.toScheme) := IsPullback.of_id_fst
    exact Eq.mp (congrArg₂
      (fun (q : G.obj i ⟶ G.obj i) (g : i.baseOpen.toScheme ⟶ i.baseOpen.toScheme) =>
        IsPullback q p p g) hm.symm hb.symm) H
  · exact (show False from f.le).elim
  · exact D.offPullback b O.val O.property (show O.val ≤ U b from f.le)
  · exact IsPullback.id_vert (X.homOfLE (show O.val ≤ T.val from f.le))

variable (hCover : W ⊔ (⨆ a, U a) = ⊤)
variable (hSep : ∀ a b, a ≠ b → U a ⊓ U b ≤ W)

def physicalFixedReesGluingData :
    let _ : (tagOpenCover U W hCover).LocallyDirected :=
      physicalTagCoverLocallyDirected U W hCover hSep
    (tagOpenCover U W hCover).RelativeGluingData := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let F : FirstCenterTag U W ⥤ Scheme.{u} := physicalFixedReesDiagram D
  let α : F ⟶ (tagOpenCover U W hCover).functorOfLocallyDirected :=
    { app := fun i => fixedReesProjection D i
      naturality := by
        intro a b f
        exact (fixedReesProjection_transition_cartesian D f).w }
  refine { functor := F, natTrans := α, equifibered := ?_ }
  intro a b f
  exact fixedReesProjection_transition_cartesian D f

variable [Finite ν]

def gluedPhysicalRees : Scheme.{u} := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let G : (tagOpenCover U W hCover).RelativeGluingData := physicalFixedReesGluingData D hCover hSep
  exact G.glued

def gluedPhysicalReesProjection : gluedPhysicalRees D hCover hSep ⟶ X := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let G : (tagOpenCover U W hCover).RelativeGluingData := physicalFixedReesGluingData D hCover hSep
  exact G.toBase

def gluedPhysicalReesChart (a : FirstCenterTag U W) :
    (physicalFixedReesDiagram D).obj a ⟶ gluedPhysicalRees D hCover hSep := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let G : (tagOpenCover U W hCover).RelativeGluingData := physicalFixedReesGluingData D hCover hSep
  change G.functor.obj a ⟶ G.glued
  exact colimit.ι G.functor a

theorem gluedPhysicalReesChart_cartesian (a : FirstCenterTag U W) :
    IsPullback (fixedReesProjection D a) (gluedPhysicalReesChart D hCover hSep a)
      a.baseOpen.ι (gluedPhysicalReesProjection D hCover hSep) := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let G : (tagOpenCover U W hCover).RelativeGluingData := physicalFixedReesGluingData D hCover hSep
  change IsPullback (G.natTrans.app a) (colimit.ι G.functor a)
    ((tagOpenCover U W hCover).f a) G.toBase
  exact G.isPullback_natTrans_ι_toBase a

theorem gluedPhysicalRees_isIso_over_complement :
    IsIso ((gluedPhysicalReesProjection D hCover hSep) ∣_ W) := by
  let b := gluedPhysicalReesProjection D hCover hSep
  let a : FirstCenterTag U W := FirstCenterTag.off W le_rfl
  let j : W.toScheme ⟶ gluedPhysicalRees D hCover hSep := gluedPhysicalReesChart D hCover hSep a
  have H : IsPullback (𝟙 W.toScheme) j W.ι b :=
    gluedPhysicalReesChart_cartesian D hCover hSep a
  let H' := isPullback_morphismRestrict b W
  let e : W.toScheme ≅ (b ⁻¹ᵁ W).toScheme := H.isoIsPullback _ _ H'
  have h : e.hom ≫ (b ∣_ W) = 𝟙 W.toScheme := H.isoIsPullback_hom_fst _ _ H'
  let _ : IsIso (e.hom ≫ (b ∣_ W)) := h.symm ▸ (inferInstance : IsIso (𝟙 W.toScheme))
  exact IsIso.of_isIso_comp_left e.hom (b ∣_ W)

end
end BiranII.SecondRelativeReesFixedGluing
