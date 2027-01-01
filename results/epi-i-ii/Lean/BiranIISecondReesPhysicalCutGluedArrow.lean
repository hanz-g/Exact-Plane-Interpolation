import BiranIISecondReesPhysicalCutCocone
import BiranIISecondRelativeReesFixedGluing

/-! Canonical descent from the relative gluing of the true cut charts to
the physical cut. Both the component arrows and the map to the first
physical zero fiber remain literal. -/
namespace BiranII.SecondReesPhysicalCutGluedArrow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeTagCover
open BiranII.SecondRelativeTagDirected BiranII.SecondRelativeReesFixedDiagram
open BiranII.SecondRelativeReesFixedGluing BiranII.SecondReesPhysicalCutChartData
open BiranII.SecondReesPhysicalCutCocone
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {F Z : Scheme.{u}} {ν : Type w} [Finite ν] {A P : ν → Scheme.{u}}
variable {U : ν → F.Opens} {W : F.Opens} {b : Z ⟶ F}
variable {jCut : ∀ a, A a ⟶ F} {p : ∀ a, P a ⟶ A a}
variable {ℓ : ∀ a, P a ⟶ Z} {off : W.toScheme ⟶ Z}
variable (D : PhysicalCutReesCharts U W b jCut p ℓ off)
variable (hCover : W ⊔ (⨆ a, U a) = ⊤)
variable (hSep : ∀ a c, a ≠ c → U a ⊓ U c ≤ W)

def physicalCutFromRelativeGluing :
    gluedPhysicalRees D.chartData hCover hSep ⟶ Z := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let rel : (tagOpenCover U W hCover).RelativeGluingData :=
    physicalFixedReesGluingData D.chartData hCover hSep
  let c : Cocone rel.functor := physicalCutCocone D
  change rel.glued ⟶ Z
  exact colimit.desc rel.functor c

theorem physicalCutFromRelativeGluing_chart (a : FirstCenterTag U W) :
    gluedPhysicalReesChart D.chartData hCover hSep a ≫ physicalCutFromRelativeGluing D hCover hSep =
      physicalCutTagArrow D a := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let rel : (tagOpenCover U W hCover).RelativeGluingData :=
    physicalFixedReesGluingData D.chartData hCover hSep
  let c : Cocone rel.functor := physicalCutCocone D
  change colimit.ι rel.functor a ≫ colimit.desc rel.functor c = c.ι.app a
  exact colimit.ι_desc c a

theorem physicalCutFromRelativeGluing_toBase :
    physicalCutFromRelativeGluing D hCover hSep ≫ b =
      gluedPhysicalReesProjection D.chartData hCover hSep := by
  let _ : (tagOpenCover U W hCover).LocallyDirected :=
    physicalTagCoverLocallyDirected U W hCover hSep
  let rel : (tagOpenCover U W hCover).RelativeGluingData :=
    physicalFixedReesGluingData D.chartData hCover hSep
  let q : gluedPhysicalRees D.chartData hCover hSep ⟶ Z := physicalCutFromRelativeGluing D hCover hSep
  change q ≫ b = rel.toBase
  refine colimit.hom_ext (fun a => ?_)
  let j : rel.functor.obj a ⟶ rel.glued := colimit.ι rel.functor a
  change j ≫ (q ≫ b) = j ≫ rel.toBase
  have h : j ≫ q = physicalCutTagArrow D a := physicalCutFromRelativeGluing_chart D hCover hSep a
  have hBase : j ≫ rel.toBase = fixedReesProjection D.chartData a ≫ a.baseOpen.ι :=
    (gluedPhysicalReesChart_cartesian D.chartData hCover hSep a).w.symm
  have hAssoc : j ≫ (q ≫ b) = (j ≫ q) ≫ b := (Category.assoc j q b).symm
  have hComp : (j ≫ q) ≫ b = physicalCutTagArrow D a ≫ b :=
    congrArg (fun (m : rel.functor.obj a ⟶ Z) => m ≫ b) h
  have hChartBase : physicalCutTagArrow D a ≫ b = fixedReesProjection D.chartData a ≫ a.baseOpen.ι :=
    physicalCutTagArrow_toBase D a
  exact hAssoc.trans (hComp.trans (hChartBase.trans hBase.symm))

end
end BiranII.SecondReesPhysicalCutGluedArrow
