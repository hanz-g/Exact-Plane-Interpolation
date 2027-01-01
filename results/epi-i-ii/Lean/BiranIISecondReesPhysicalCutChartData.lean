import BiranIISecondRelativeReesFixedDiagram
import BiranIISecondReesPhysicalCutMarkedOpenCore
import BiranIISecondReesPhysicalCutMixedOverlapCore

/-! Closed relative chart data from the same physical cut arrows. The input
is the actual chart comparison and its range, not a gluing compatibility
assumption. -/
namespace BiranII.SecondReesPhysicalCutChartData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.SecondRelativeReesFixedDiagram
open BiranII.SecondReesPhysicalCutMarkedOpenCore BiranII.SecondReesPhysicalCutMixedOverlapCore
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {F Z : Scheme.{u}} {ν : Type w} {A P : ν → Scheme.{u}}
variable (U : ν → F.Opens) (W : F.Opens) (b : Z ⟶ F)
variable (jCut : ∀ a, A a ⟶ F) (p : ∀ a, P a ⟶ A a)
variable (ℓ : ∀ a, P a ⟶ Z) (off : W.toScheme ⟶ Z)

/-- All arrows used in the intrinsic closed gluing retain their original
affine cut charts and their comparison maps into the actual physical cut. -/
structure PhysicalCutReesCharts where
  affineIso (a : ν) : A a ≅ (U a).toScheme
  affineFac (a : ν) : (affineIso a).hom ≫ (U a).ι = jCut a
  cartesian (a : ν) : IsPullback (p a ≫ (affineIso a).hom) (ℓ a) (U a).ι b
  offCartesian : IsPullback (𝟙 W.toScheme) off W.ι b
  mixed (a : ν) (O : F.Opens) (_hO : O ≤ W) (_hU : O ≤ U a) : O.toScheme ⟶ P a
  mixedCartesian (a : ν) (O : F.Opens) (hO : O ≤ W) (hU : O ≤ U a) :
    IsPullback (mixed a O hO hU) (𝟙 O.toScheme) (p a ≫ (affineIso a).hom) (F.homOfLE hU)
  mixedIntoCut (a : ν) (O : F.Opens) (hO : O ≤ W) (hU : O ≤ U a) :
    mixed a O hO hU ≫ ℓ a = F.homOfLE hO ≫ off

def PhysicalCutReesCharts.chartData
    (D : PhysicalCutReesCharts U W b jCut p ℓ off) : ReesChartData U W where
  piece := P
  projection := fun a => p a ≫ (D.affineIso a).hom
  offLift := D.mixed
  offPullback := D.mixedCartesian

def physicalCutReesCharts
    (hOpen : ∀ a, IsOpenImmersion (jCut a))
    (hRange : ∀ a, Set.range (jCut a) = (U a : Set ↥F))
    (H : ∀ a, IsPullback (p a) (ℓ a) (jCut a) b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b) :
    PhysicalCutReesCharts U W b jCut p ℓ off := by
  have hMarked : ∀ a, ∃ e : A a ≅ (U a).toScheme,
      e.hom ≫ (U a).ι = jCut a ∧ IsPullback (p a ≫ e.hom) (ℓ a) (U a).ι b := by
    intro a
    let _ : IsOpenImmersion (jCut a) := hOpen a
    exact physical_cut_marked_chart_over_its_range (U a) (jCut a) (hRange a) (p a) (ℓ a) b (H a)
  let es : ∀ a, A a ≅ (U a).toScheme := fun a => Classical.choose (hMarked a)
  have he (a : ν) : (es a).hom ≫ (U a).ι = jCut a :=
    (Classical.choose_spec (hMarked a)).1
  have hC (a : ν) : IsPullback (p a ≫ (es a).hom) (ℓ a) (U a).ι b :=
    (Classical.choose_spec (hMarked a)).2
  have hMix (a : ν) (O : F.Opens) (hO : O ≤ W) (hU : O ≤ U a) :
      ∃ γ : O.toScheme ⟶ P a,
        IsPullback γ (𝟙 O.toScheme) (p a ≫ (es a).hom) (F.homOfLE hU) ∧
        γ ≫ ℓ a = F.homOfLE hO ≫ off :=
    physical_cut_mixed_overlap_transition b W (U a) O hO hU off (ℓ a) (p a ≫ (es a).hom) Hoff (hC a)
  exact
    { affineIso := es
      affineFac := he
      cartesian := hC
      offCartesian := Hoff
      mixed := fun a O hO hU => Classical.choose (hMix a O hO hU)
      mixedCartesian := fun a O hO hU => (Classical.choose_spec (hMix a O hO hU)).1
      mixedIntoCut := fun a O hO hU => (Classical.choose_spec (hMix a O hO hU)).2 }

end
end BiranII.SecondReesPhysicalCutChartData
