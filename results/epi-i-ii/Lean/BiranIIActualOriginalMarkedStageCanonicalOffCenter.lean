import BiranIIJointOrdinarySmoothMarks
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! Native top differential forms agree on the actual common
off-centre open of the original marked blowup, independently of the
exceptional prime roster or Picard excision. The original ground
and exact two open immersions are retained. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

private theorem canonical_open_pullback
    (k : Type u) [Field k] {V Y : Scheme.{u}}
    [V.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (V ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
    (f : V ⟶ Y) [f.IsOver (Spec (.of k))] [IsOpenImmersion f] :
    LineBundleClass.pullback f (mk (Y.canonicalBundle k 2)) =
      mk (V.canonicalBundle k 2) := by
  rw [LineBundleClass.pullback_mk]
  apply mk_eq_mk_iff.mpr
  change Nonempty (((Scheme.Modules.pullback f).obj
    ((SheafOfModules.exteriorPower Y.sheaf 2).obj (Y.relativeDifferentials k))) ≅
      (SheafOfModules.exteriorPower V.sheaf 2).obj (V.relativeDifferentials k))
  let e : ((Scheme.Modules.pullback f).obj (Y.relativeDifferentials k)) ≅
      V.relativeDifferentials k :=
    ((Scheme.Modules.restrictFunctorIsoPullback f).symm.app (Y.relativeDifferentials k)) ≪≫
      TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso k f
  exact ⟨asIso ((Scheme.Modules.pullbackExteriorPowerComparison f 2).app
    (Y.relativeDifferentials k)) ≪≫
      (SheafOfModules.exteriorPower V.sheaf 2).mapIso e⟩

theorem actual_original_marked_stage_canonical_off_center
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
      inferInstanceAs (SmoothOfRelativeDimension 2 π)
    let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
      smooth_marks π m hbase distinct
    let V : X.Opens := (I.comap β).support.compl
    LineBundleClass.pullback V.ι
      (mk (X.canonicalBundle k 2) *
        (LineBundleClass.pullback β (mk (Y.canonicalBundle k 2)))⁻¹) = 1 := by
  intro I X β ovY ovX smY smX V
  let _ : Y.Over (Spec (.of k)) := ovY
  let _ : X.Over (Spec (.of k)) := ovX
  let _ : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := smY
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := smX
  let _ : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hbase distinct
  let f : V.toScheme ⟶ Y := V.ι ≫ β
  let _ : IsOpenImmersion f := I.isOpenImmersion_compl_support_ι_comp_blowupToBase
  let _ : V.toScheme.Over (Spec (.of k)) := ⟨V.ι ≫ (β ≫ π)⟩
  let _ : V.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : f.IsOver (Spec (.of k)) := ⟨Category.assoc V.ι β π⟩
  let _ : SmoothOfRelativeDimension 2 (V.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+2) (V.ι ≫ (β ≫ π)))
  let KX := mk (X.canonicalBundle k 2)
  let KY := mk (Y.canonicalBundle k 2)
  have hResX : LineBundleClass.pullback V.ι KX = mk (V.toScheme.canonicalBundle k 2) :=
    canonical_open_pullback k V.ι
  have hResY : LineBundleClass.pullback f KY = mk (V.toScheme.canonicalBundle k 2) :=
    canonical_open_pullback k f
  change LineBundleClass.pullback V.ι (KX * (LineBundleClass.pullback β KY)⁻¹) = 1
  rw [LineBundleClass.pullback_mul,LineBundleClass.pullback_inv,LineBundleClass.pullback_comp]
  change LineBundleClass.pullback V.ι KX * (LineBundleClass.pullback f KY)⁻¹ = 1
  rw [hResX,hResY,mul_inv_cancel]

end
end BiranII.JointOrdinary
