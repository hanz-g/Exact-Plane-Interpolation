import BiranIIOriginalFiniteTwoStageOrdinarySingletonConvex
import BiranIICountableLine
import Mathlib.Data.Set.Countable

/-! The ordinary singleton of Paper II Eq.(11.3) can be chosen once
for ALL integral tests on the same fixed other-marked surface.
This is the actual same off-center Cartesian chart and actual second
official blowup from the checked ordinary singleton theorem. Only
countably many nonzero polynomial root sets are excluded; no rank
computation or new geometric replacement is used. -/
namespace BiranII.OriginalFiniteTwoStageVeryGeneralOrdinarySingleton
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.OriginalFiniteTwoStageOrdinarySingletonConvex
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_finite_two_stage_very_general_ordinary_singleton
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨originalGlobalFirstGround p⟩
    ∃ a : k, (∀ j, a ≠ (p j).1) ∧
      ∃ hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0,
        ∃ v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ (originalFiniteProjectiveCenter p).blowup,
          IsOpenImmersion v ∧
          IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
            (ordinarySingletonPlaneChart p a) (originalFiniteProjectiveCenter p).blowupToBase ∧
          v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a ∧
          ∃ bad : Set k, bad.Countable ∧ (∃ t : k, t ∉ bad) ∧
            ∀ t : k, t ∉ bad →
              let m := originalOrdinarySingletonMark p a hs v t
              let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup) :=
                fun b => b.elim m q
              let I₂ := ⨅ b, (q' b).ker
              let β₂ := I₂.blowupToBase
              let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ originalGlobalFirstGround p⟩
              m ≫ (originalFiniteProjectiveCenter p).blowupToBase = originalPointX₀ a t ∧
              (∀ b, q' b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k))) ∧
              Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
              ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℕ) (n : ℕ),
                let L := originalFiniteProjectiveWeightedLine p nV degree
                let K (r : ℕ) := m.ker ^ r * ∏ b, (q b).ker ^ nH b
                let L₂ (r : ℕ) := siteTensor ((Scheme.Modules.pullback β₂).obj L) ((K r).comap β₂).sheaf
                (∀ r : ℕ, Module.Finite k Γ(L₂ r,⊤)) ∧
                2 * Module.finrank k Γ(L₂ (n+1),⊤) ≤
                  Module.finrank k Γ(L₂ n,⊤) + Module.finrank k Γ(L₂ (n+2),⊤) + 1 := by
  classical
  intro ov
  let Y := (originalFiniteProjectiveCenter p).blowup
  let π := originalGlobalFirstGround p
  let _ : Y.Over (Spec (CommRingCat.of k)) := ov
  obtain ⟨a,ha,hs,v,hOpen,hPB,hv,hAll⟩ :=
    actual_original_finite_two_stage_ordinary_singleton_convex p hp q hq hDistinct
  refine ⟨a,ha,hs,v,hOpen,hPB,hv,?_⟩
  let C := (ι → ℕ) × ℤ × (ρ → ℕ) × ℕ
  let _ : Countable C := inferInstanceAs (Countable ((ι → ℕ) × ℤ × (ρ → ℕ) × ℕ))
  let P (w : C) (t : k) : Prop :=
    let L := originalFiniteProjectiveWeightedLine p w.1 w.2.1
    let m := originalOrdinarySingletonMark p a hs v t
    let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ Y) := fun b => b.elim m q
    let I₂ := ⨅ b, (q' b).ker
    let β₂ := I₂.blowupToBase
    let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ π⟩
    let K (r : ℕ) := m.ker ^ r * ∏ b, (q b).ker ^ w.2.2.1 b
    let L₂ (r : ℕ) := siteTensor ((Scheme.Modules.pullback β₂).obj L) ((K r).comap β₂).sheaf
    m ≫ (originalFiniteProjectiveCenter p).blowupToBase = originalPointX₀ a t ∧
      (∀ b, q' b ≫ π = 𝟙 (Spec (CommRingCat.of k))) ∧
      Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
      (∀ r : ℕ, Module.Finite k Γ(L₂ r,⊤)) ∧
      2 * Module.finrank k Γ(L₂ (w.2.2.2+1),⊤) ≤
        Module.finrank k Γ(L₂ w.2.2.2,⊤) + Module.finrank k Γ(L₂ (w.2.2.2+2),⊤) + 1
  have hOp (w : C) : ∃ D : Polynomial k, D ≠ 0 ∧ ∀ t : k, D.eval t ≠ 0 → P w t := by
    obtain ⟨D,hD,_hEx,hRank⟩ := hAll w.1 w.2.1 w.2.2.1 w.2.2.2
    exact ⟨D,hD,hRank⟩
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
  let w₀ : C := (fun _ => 0,0,fun _ => 0,0)
  obtain ⟨hMarked,hGround,hInj,_hFinite,_hRank⟩ := hR w₀ t (hEval w₀)
  refine ⟨hMarked,hGround,hInj,?_⟩
  intro nV degree nH n
  let w : C := (nV,degree,nH,n)
  obtain ⟨_hMarked,_hGround,_hInj,hFinite,hRank⟩ := hR w t (hEval w)
  exact ⟨hFinite,hRank⟩

end
end BiranII.OriginalFiniteTwoStageVeryGeneralOrdinarySingleton
