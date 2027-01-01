import BiranIIOriginalSecondSelectedCentralFixedResidueHOneDimension
import BiranIIOriginalFirstPrebaseStrictWeightedSelectedHOneDefect
import BiranIIOriginalSecondSelectedCentralVerticalCohomology

/-! Actual chosen-residue combination of the independently proved native
F1 dimension row, the original old weighted base-evaluation defect, and
the original D local Gamma dimensions transported through actual
ground-linear component comparisons. All horizontal labels are retained
by the literal FOwn; no modified marking or generic rank axiom.
This is a connector of already justified producer conclusions, not a
proof of the original physical existential or H²/semicontinuity. -/
namespace BiranII.NativeChosenResidueTotalHOneDefect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeGroundLineCohomologyComparison BiranII.OriginalCentralHOneDimensionResult
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
attribute [local instance] nativeClosedIdealActualGround

private theorem chosenResidueRankAdd
    (central rankTheta rankBase seam old inner gamma base jet : ℕ)
    (hRank : central + rankTheta = seam + (old + inner))
    (hOld : old + rankBase = base + jet)
    (hSum : inner = gamma) :
    central + rankTheta + rankBase = seam + base + jet + gamma := by
  omega

theorem actual_native_same_chosen_residue_HOne_total_defect
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (Mcentral : X.Modules) (p : ι → (Spec (CommRingCat.of k) ⟶ Y)) (D₀ : Y.Modules)
    (nV : ι → ℕ) {Marks : ι → Type w'} (FOwn : ∀ i, Finset (Marks i))
    (hWeight : ∀ i, Marks i → ℕ) (P₀ : ∀ i, Marks i → k × k)
    (Bsel : ι → Scheme.{u}) (rB : ∀ i, Bsel i ⟶ Spec (CommRingCat.of k))
    (Mlocal : ∀ i, (Bsel i).Modules)
    (hF1 : CentralHOneDimensionResult k rX I J Mcentral nV)
    (hOld :
      let _ : Fintype ι := Fintype.ofFinite ι
      let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
      let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let Kbase : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ nV i
      Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj Mcentral) 1) +
        Module.finrank k (LinearMap.range
          (nativeActualGroundSectionsMap k (nativePushPullLineUnit Kbase.subschemeι D₀))) =
      Module.finrank k (Cohomology D₀ 1) + BiranII.jetLength nV)
    (hC : ∀ i, GroundLineCohomologyComparison k (rB i) ((J i).subschemeι ≫ rX)
      (Mlocal i) ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral))
    (hGamma : ∀ i, let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
      Module.finrank k (Cohomology (Mlocal i) 1) =
        Module.finrank k (BiranII.Targets k (fun a : FOwn i => hWeight i a.val) ⧸
          LinearMap.range (BiranII.atSites (fun a : FOwn i => hWeight i a.val)
            (fun a : FOwn i => P₀ i a.val) (nV i+1)))) :
      let _ : Fintype ι := Fintype.ofFinite ι
      let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
      let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let Kbase : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ nV i
      let Gamma (i : ι) : ℕ :=
        Module.finrank k (BiranII.Targets k (fun a : FOwn i => hWeight i a.val) ⧸
          LinearMap.range (BiranII.atSites (fun a : FOwn i => hWeight i a.val)
            (fun a : FOwn i => P₀ i a.val) (nV i+1)))
      Module.Finite k (Cohomology Mcentral 1) ∧
      Module.finrank k (Cohomology Mcentral 1) +
        Module.finrank k (LinearMap.range (nativeSelectedClosedLineDifference k I J Mcentral)) +
        Module.finrank k (LinearMap.range
          (nativeActualGroundSectionsMap k (nativePushPullLineUnit Kbase.subschemeι D₀))) =
      (∑ i, (nV i + 1)) + Module.finrank k (Cohomology D₀ 1) +
        BiranII.jetLength nV + ∑ i, Gamma i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let Kbase : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ nV i
  let Gamma (i : ι) : ℕ :=
    Module.finrank k (BiranII.Targets k (fun a : FOwn i => hWeight i a.val) ⧸
      LinearMap.range (BiranII.atSites (fun a : FOwn i => hWeight i a.val)
        (fun a : FOwn i => P₀ i a.val) (nV i+1)))
  let old := Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj Mcentral) 1)
  let inner (i : ι) := Module.finrank k
    (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral) 1)
  let rankTheta := Module.finrank k (LinearMap.range (nativeSelectedClosedLineDifference k I J Mcentral))
  let rankBase := Module.finrank k (LinearMap.range
    (nativeActualGroundSectionsMap k (nativePushPullLineUnit Kbase.subschemeι D₀)))
  have hI : ∀ i, inner i = Gamma i := by
    intro i
    let _ : (Bsel i).Over (Spec (CommRingCat.of k)) := ⟨rB i⟩
    let _ : (J i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨(J i).subschemeι ≫ rX⟩
    obtain ⟨e⟩ : Nonempty (Cohomology (Mlocal i) 1 ≃ₗ[k]
        Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral) 1) := hC i 1
    exact e.finrank_eq.symm.trans (hGamma i)
  have hSum : (∑ i, inner i) = ∑ i, Gamma i :=
    Finset.sum_congr rfl (fun i _ => hI i)
  have hRank : Module.finrank k (Cohomology Mcentral 1) + rankTheta =
      (∑ i, (nV i + 1)) + (old + ∑ i, inner i) := hF1.2.2
  have hRankOld : old + rankBase = Module.finrank k (Cohomology D₀ 1) + BiranII.jetLength nV :=
    hOld
  change Module.Finite k (Cohomology Mcentral 1) ∧
    Module.finrank k (Cohomology Mcentral 1) + rankTheta + rankBase =
      (∑ i, (nV i + 1)) + Module.finrank k (Cohomology D₀ 1) + BiranII.jetLength nV + ∑ i, Gamma i
  exact ⟨hF1.1, chosenResidueRankAdd
    (Module.finrank k (Cohomology Mcentral 1)) rankTheta rankBase
    (∑ i, (nV i + 1)) old (∑ i, inner i) (∑ i, Gamma i)
    (Module.finrank k (Cohomology D₀ 1)) (BiranII.jetLength nV)
    hRank hRankOld hSum⟩

end
end BiranII.NativeChosenResidueTotalHOneDefect
