import BiranIISecondReesPhysicalCutChartData

/-! The actual closed affine maps and the off-center map form a cocone
to the same physical closed fiber, with the same map to F. -/
namespace BiranII.SecondReesPhysicalCutCocone
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeReesFixedDiagram
open BiranII.SecondReesPhysicalCutChartData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {F Z : Scheme.{u}} {ν : Type w} {A P : ν → Scheme.{u}}
variable {U : ν → F.Opens} {W : F.Opens} {b : Z ⟶ F}
variable {jCut : ∀ a, A a ⟶ F} {p : ∀ a, P a ⟶ A a}
variable {ℓ : ∀ a, P a ⟶ Z} {off : W.toScheme ⟶ Z}
variable (D : PhysicalCutReesCharts U W b jCut p ℓ off)

def physicalCutTagArrow (a : FirstCenterTag U W) :
    (physicalFixedReesDiagram D.chartData).obj a ⟶ Z := by
  rcases a with ⟨a | O⟩
  · exact ℓ a
  · exact F.homOfLE O.property ≫ off

theorem physicalCutTagArrow_naturality {a c : FirstCenterTag U W} (f : a ⟶ c) :
    (physicalFixedReesDiagram D.chartData).map f ≫ physicalCutTagArrow D c =
      physicalCutTagArrow D a := by
  rcases a with ⟨a | O⟩ <;> rcases c with ⟨c | T⟩
  · have e : a = c := f.le
    subst c
    let i : FirstCenterTag U W := ⟨Sum.inl a⟩
    let fd : FirstCenterTag U W ⥤ Scheme.{u} := physicalFixedReesDiagram D.chartData
    let ff : i ⟶ i := f
    let u₀ : fd.obj i ⟶ Z := physicalCutTagArrow D i
    change fd.map ff ≫ u₀ = u₀
    have hf : ff = 𝟙 i := Subsingleton.elim _ _
    calc
      fd.map ff ≫ u₀ = fd.map (𝟙 i) ≫ u₀ :=
        congrArg (fun g : i ⟶ i => fd.map g ≫ u₀) hf
      _ = (𝟙 (fd.obj i)) ≫ u₀ := congrArg (· ≫ u₀) (fd.map_id i)
      _ = u₀ := Category.id_comp u₀
  · exact (show False from f.le).elim
  · exact D.mixedIntoCut c O.val O.property (show O.val ≤ U c from f.le)
  · change (F.homOfLE (show O.val ≤ T.val from f.le)) ≫
      (F.homOfLE T.property ≫ off) = F.homOfLE O.property ≫ off
    rw [← Category.assoc, F.homOfLE_homOfLE]

theorem physicalCutTagArrow_toBase (a : FirstCenterTag U W) :
    physicalCutTagArrow D a ≫ b = fixedReesProjection D.chartData a ≫ a.baseOpen.ι := by
  rcases a with ⟨a | O⟩
  · exact (D.cartesian a).w.symm
  · change (F.homOfLE O.property ≫ off) ≫ b = (𝟙 O.val.toScheme) ≫ O.val.ι
    calc
      _ = F.homOfLE O.property ≫ (off ≫ b) := Category.assoc _ _ _
      _ = F.homOfLE O.property ≫ W.ι :=
        congrArg (F.homOfLE O.property ≫ ·)
          (D.offCartesian.w.symm.trans (Category.id_comp _))
      _ = O.val.ι := F.homOfLE_ι O.property
      _ = _ := (Category.id_comp _).symm

def physicalCutCocone : Cocone (physicalFixedReesDiagram D.chartData) where
  pt := Z
  ι :=
    { app := physicalCutTagArrow D
      naturality := fun _ _ f =>
        (physicalCutTagArrow_naturality D f).trans (Category.comp_id _).symm }

end
end BiranII.SecondReesPhysicalCutCocone
