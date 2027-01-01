import BiranIISecondReesPhysicalCutGluedArrow
import BiranIISecondReesPhysicalCutCoverCore
import BiranIISecondReesPhysicalCutGluedIsoCore

/-! On the fixed chart data the canonical comparison, not just an
unspecified isomorphism of schemes, is an iso over the physical first cut. -/
namespace BiranII.SecondReesPhysicalCutGluedIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeReesFixedDiagram
open BiranII.SecondRelativeReesFixedGluing BiranII.SecondReesPhysicalCutChartData
open BiranII.SecondReesPhysicalCutCocone BiranII.SecondReesPhysicalCutGluedArrow
open BiranII.SecondReesPhysicalCutCoverCore BiranII.SecondReesPhysicalCutGluedIsoCore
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

theorem physicalCutFromRelativeGluing_isIso :
    IsIso (physicalCutFromRelativeGluing D hCover hSep) := by
  let H : Scheme.{u} := gluedPhysicalRees D.chartData hCover hSep
  let q : H ⟶ Z := physicalCutFromRelativeGluing D hCover hSep
  let bH : H ⟶ F := gluedPhysicalReesProjection D.chartData hCover hSep
  have hF : q ≫ b = bH := physicalCutFromRelativeGluing_toBase D hCover hSep
  let inc (a : ν) : (U a).toScheme ⟶ F := (U a).ι
  let pp (a : ν) : P a ⟶ (U a).toScheme := D.chartData.projection a
  have hO (a : ν) : IsOpenImmersion (ℓ a) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (D.cartesian a) inferInstance
  have hOff : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) D.offCartesian inferInstance
  let Q := actual_rees_physical_cut_open_cover b U W hCover inc pp ℓ off
    (fun a => (U a).range_ι) D.cartesian D.offCartesian hO hOff
  let chartH (a : FirstCenterTag U W) : (physicalFixedReesDiagram D.chartData).obj a ⟶ H :=
    gluedPhysicalReesChart D.chartData hCover hSep a
  let r : ∀ a : Q.I₀, Q.X a ⟶ H := by
    change ∀ a : Option ν, Q.X a ⟶ H
    intro a
    cases a with
    | none => exact chartH (FirstCenterTag.off W le_rfl)
    | some a => exact chartH (FirstCenterTag.marked a)
  refine physical_cut_comparison_isIso_of_cover q Q r ?_
  change ∀ a : Option ν, IsPullback (𝟙 (Q.X a)) (r a) (Q.f a) q
  intro a
  cases a with
  | none =>
    let i : FirstCenterTag U W := FirstCenterTag.off W le_rfl
    have HH : IsPullback (𝟙 W.toScheme) (chartH i) W.ι bH :=
      gluedPhysicalReesChart_cartesian D.chartData hCover hSep i
    have hChart : chartH i ≫ q = F.homOfLE (le_rfl : W ≤ W) ≫ off :=
      physicalCutFromRelativeGluing_chart D hCover hSep i
    have hChart' : chartH i ≫ q = off :=
      hChart.trans (by rw [F.homOfLE_rfl, Category.id_comp])
    exact physical_cut_comparison_chart_cartesian HH D.offCartesian hF hChart'
  | some a =>
    let i : FirstCenterTag U W := FirstCenterTag.marked a
    have HH : IsPullback (pp a) (chartH i) (U a).ι bH :=
      gluedPhysicalReesChart_cartesian D.chartData hCover hSep i
    have hChart : chartH i ≫ q = ℓ a :=
      physicalCutFromRelativeGluing_chart D hCover hSep i
    exact physical_cut_comparison_chart_cartesian HH (D.cartesian a) hF hChart

def physicalCutRelativeGluingIso : gluedPhysicalRees D.chartData hCover hSep ≅ Z := by
  let _ : IsIso (physicalCutFromRelativeGluing D hCover hSep) :=
    physicalCutFromRelativeGluing_isIso D hCover hSep
  exact asIso (physicalCutFromRelativeGluing D hCover hSep)

theorem physicalCutRelativeGluingIso_toBase :
    (physicalCutRelativeGluingIso D hCover hSep).hom ≫ b =
      gluedPhysicalReesProjection D.chartData hCover hSep :=
  physicalCutFromRelativeGluing_toBase D hCover hSep

theorem physicalCutRelativeGluingIso_onChart (a : FirstCenterTag U W) :
    gluedPhysicalReesChart D.chartData hCover hSep a ≫
      (physicalCutRelativeGluingIso D hCover hSep).hom = physicalCutTagArrow D a :=
  physicalCutFromRelativeGluing_chart D hCover hSep a

end
end BiranII.SecondReesPhysicalCutGluedIso
