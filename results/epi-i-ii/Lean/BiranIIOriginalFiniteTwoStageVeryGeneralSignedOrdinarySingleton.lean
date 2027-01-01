import BiranIIOriginalFiniteTwoStageSignedOrdinarySingletonRank
import BiranIICountableLine
import Mathlib.Data.Set.Countable

/-! Original q:14 signed ordinary singleton: one actual choice of the
same off-center curve and one countable excluded slope set works for
all integral tests simultaneously, including fixed orders -1.
The existing actual signed rank witnesses are chosen on the same
fixed p/q and lift v. No new dimension or numerical rank proof. -/
namespace BiranII.OriginalFiniteTwoStageVeryGeneralSignedOrdinarySingleton
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.OriginalFiniteTwoStageSignedOrdinarySingletonRank
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_finite_two_stage_very_general_signed_ordinary_singleton
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let _ : X₁.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
    ∃ a : k, (∀ j, a ≠ (p j).1) ∧
      ∃ hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0,
        ∃ v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ X₁,
          IsOpenImmersion v ∧
          IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
            (ordinarySingletonPlaneChart p a) β₁ ∧
          v ≫ β₁ = ordinarySingletonPlaneChart p a ∧
          ∃ bad : Set k, bad.Countable ∧ (∃ t : k, t ∉ bad) ∧
            ∀ t : k, t ∉ bad →
              let m := originalOrdinarySingletonMark p a hs v t
              let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ X₁) := fun b => b.elim m q
              m ≫ β₁ = originalPointX₀ a t ∧
              (∀ b, q' b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k))) ∧
              Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
              ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℤ) (_hnH : ∀ b, -1 ≤ nH b) (n : ℕ),
                let L := originalFiniteProjectiveWeightedLine p nV degree
                ∃ hL : HasNativeCofinalFrames L,
                  SignedOrdinaryMovingClassData (originalGlobalFirstGround p) q' L hL nH n := by
  classical
  intro X₁ β₁ over₁
  let π := originalGlobalFirstGround p
  let _ : X₁.Over (Spec (CommRingCat.of k)) := over₁
  obtain ⟨a,ha,hs,v,hOpen,hPB,hv,hAll⟩ :=
    actual_original_finite_two_stage_signed_ordinary_singleton_rank p hp q hq hDistinct
  refine ⟨a,ha,hs,v,hOpen,hPB,hv,?_⟩
  let Orders := {u : ρ → ℤ // ∀ b, -1 ≤ u b}
  let C := (ι → ℕ) × ℤ × Orders × ℕ
  let _ : Countable C :=
    inferInstanceAs (Countable ((ι → ℕ) × ℤ × {u : ρ → ℤ // ∀ b, -1 ≤ u b} × ℕ))
  let P (w : C) (t : k) : Prop :=
    let L := originalFiniteProjectiveWeightedLine p w.1 w.2.1
    let m := originalOrdinarySingletonMark p a hs v t
    let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ X₁) := fun b => b.elim m q
    m ≫ β₁ = originalPointX₀ a t ∧
      (∀ b, q' b ≫ π = 𝟙 (Spec (CommRingCat.of k))) ∧
      Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
      ∃ hL : HasNativeCofinalFrames L,
        SignedOrdinaryMovingClassData π q' L hL w.2.2.1.val w.2.2.2
  have hOp (w : C) : ∃ D : Polynomial k, D ≠ 0 ∧ ∀ t : k, D.eval t ≠ 0 → P w t := by
    obtain ⟨hL,D,hD,_hEx,hR⟩ :=
      hAll w.1 w.2.1 w.2.2.1.val w.2.2.1.property w.2.2.2
    refine ⟨D,hD,?_⟩
    intro t ht
    obtain ⟨hMarked,hGround,hInj,hData⟩ := hR t ht
    exact ⟨hMarked,hGround,hInj,hL,hData⟩
  choose D hD hR using hOp
  let bad : Set k := ⋃ w : C, {t | Polynomial.IsRoot (D w) t}
  have hBad : bad.Countable :=
    Set.countable_iUnion (fun w => (Polynomial.finite_setOfPred_isRoot (hD w)).countable)
  have hEx : ∃ t : k, t ∉ bad := by
    obtain ⟨t,ht⟩ := BiranII.line_avoids (K := k) (δ := C) D hD
    refine ⟨t,?_⟩
    intro h
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    have hz : (D w).eval t = 0 := hw
    apply ht w
    simpa only [BiranII.lineEvaluation,Polynomial.coe_aeval_eq_eval] using hz
  refine ⟨bad,hBad,hEx,?_⟩
  intro t ht
  have hEval (w : C) : (D w).eval t ≠ 0 :=
    fun h => ht (Set.mem_iUnion.mpr ⟨w,h⟩)
  let w₀ : C := (fun _ => 0,0,⟨fun _ => 0,fun _ => show (-1 : ℤ) ≤ 0 by decide⟩,0)
  obtain ⟨hMarked,hGround,hInj,_hData⟩ := hR w₀ t (hEval w₀)
  refine ⟨hMarked,hGround,hInj,?_⟩
  intro nV degree nH hnH n
  let w : C := (nV,degree,⟨nH,hnH⟩,n)
  exact (hR w t (hEval w)).2.2.2

end
end BiranII.OriginalFiniteTwoStageVeryGeneralSignedOrdinarySingleton
