import BiranIIOriginalFiniteTwoStagePicardGeneration
import BiranIIActualOriginalOrdinarySurfaceOffFiniteMarks
import TauCeti.AlgebraicGeometry.Blowup.Modification

/-! Picard generation for a single stage of the plane construction. Smoothness and finiteness of
the marked set give the integrality hypothesis. The argument iterates along a finite chain
including infinitely near marks. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_marked_stage_picard_generation
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      ∀ a : LineBundleClass X,
        ∃ (b : LineBundleClass Y) (v : ι → ℤ),
          a = LineBundleClass.pullback β b *
            ∏ i, mk (hCart i).toInvertibleSheaf ^ v i := by
  classical
  have hX : IsIntegral ((⨅ i, (m i).ker : Y.IdealSheafData).blowup) := by
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    have hOff : (I.support.compl : Set ↥Y).Nonempty :=
      actual_original_surface_off_finite_marks_nonempty π m hbase hDistinct
    have hSupp : I.support ≠ ⊤ := by
      intro h
      obtain ⟨y,hy⟩ := hOff
      change y ∉ I.support at hy
      exact hy ((congrArg (fun U : TopologicalSpace.Closeds Y => y ∈ U) h).mpr
        (show y ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ y))
    exact I.isIntegral_blowup hSupp
  -- Resolve the exact already checked private theorem by its numeric Name.
  -- mkAppM and closeMainGoal check the application against this public type.
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let n := Lean.mkPrivateNameCore `BiranIIOriginalFiniteTwoStagePicardGeneration
        `BiranII.OriginalFiniteTwoStagePicardGeneration.markedStagePicard
      let args ← (#[`π, `m, `hbase, `hDistinct, `hX].mapM
        Lean.Meta.getFVarFromUserName : Lean.MetaM (Array Lean.Expr))
      let e ← Lean.Meta.mkAppM n args
      Lean.Elab.Tactic.closeMainGoal `markedStagePicard e

end
end BiranII.JointOrdinary
