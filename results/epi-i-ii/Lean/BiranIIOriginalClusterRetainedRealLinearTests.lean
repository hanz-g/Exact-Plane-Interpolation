import BiranIIOriginalClusterRetainedNumericTests
import BiranIIOriginalClusterRetainedPlaneSystem
import BiranIIOriginalLabelledClusterPrimeTotalCoordinates
import BiranIIOriginalFiniteTwoStageRealIntersection
import BiranIINativeRealLineSectionIntersection

/-! The original actual retained four-point clustered surface tests the
native real nef hypothesis of Paper II Theorem 10.1. Every effective
plane system uses its same literal retained line, every strict
exceptional is the actual prime class, and the real Chow intersection
is calculated in the original total-exceptional Picard coordinates.
No claim is made that the nef hypothesis holds for a particular ray. -/
namespace BiranII.OriginalClusterRetainedGeometricNef
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra
open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem
open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.NativeOfficialMarkedRetainedLineComparison
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageEulerGeometry
open Scheme.IdealSheafData


open BiranII.OriginalClusterRetainedPlaneSystem
open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalLabelledClusterPrimeTotalCoordinates
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.NativeRealLineSectionIntersection
open TauCeti TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
open scoped TensorProduct


/-- Actual real nef on a rigid native scheme. The concrete original
retained class is inserted only after fixing the actual X and its
Cartier data, not by elaborating the full blowup expression in every
occurrence of the real pairing. -/
def NativeRetainedRealNef {X : Scheme.{u}} (k : Type u) [Field k]
    [X.Over (Spec (CommRingCat.of k))] [X.IsProjectiveOver k]
    [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (N : ℝ ⊗[ℤ] Additive (LineBundleClass X)) : Prop :=
  ∀ η : CodimensionOnePoint X, 0 ≤
    (classIntersectionForm k hdim).baseChange ℝ N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))

def OriginalRetainedLinearInequalities
    (p : I ⊕ J → k × k) (o : J → Cluster k) (keep : J → Bool)
    [DecidableEq (I ⊕ J)] (R₀ : ℝ) (aV : I ⊕ J → ℝ)
    (aH : ({j : J // keep j = true} × Fin 3) → ℝ) : Prop :=
  (∀ i : I ⊕ J,
    (∑ r : {j : J // keep j = true} × Fin 3, aH r *
      ((if (Sum.inr r.1.val : I ⊕ J)=i then (1 : ℤ) else 0) : ℝ)) ≤ aV i) ∧
  (∀ (b : I → ℕ) (y : J → Orders), Criteria.Supported y keep →
    ∀ d : ℕ, Criteria.EffectiveAt b o y p d →
      (∑ i : I ⊕ J, aV i * ((Sum.elim b (fun j => (y j).l) : I ⊕ J → ℕ) i : ℝ)) +
        (∑ r : {j : J // keep j = true} × Fin 3,
          aH r * (originalClusterNearWeight y (r.1.val,r.2) : ℝ)) ≤ R₀*(d : ℝ))

private theorem actual_real_line_pairing_bound {X : Scheme.{u}} (k : Type u) [Field k]
    [X.Over (Spec (CommRingCat.of k))] [X.IsProjectiveOver k]
    [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hdim : topologicalKrullDim X ≤ 2)
    (N : ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (hnef : NativeRetainedRealNef k hdim N)
    (M : InvertibleSheaf X) (s : Γ(M.obj,⊤)) (hs : s ≠ 0)
    (L : LineBundleClass X) (hL : mk M = L)
    (x y z : ℝ)
    (hPair : (classIntersectionForm k hdim).baseChange ℝ N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul L) = x-y-z) :
    y+z ≤ x := by
  have h := actual_native_real_line_section_intersection_nonnegative k hdim N M hnef s hs
  rw [hL,hPair] at h
  linarith only [h]


theorem actual_original_cluster_retained_real_linear_tests
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k) (hs : ∀ j, s j ≠ 0)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hOther : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b))
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i))
    (keep : J → Bool) :
    let RetJ := {j : J // keep j = true}
    let Ret := RetJ × Fin 3
    let ιR (r : Ret) : J × Fin 3 := (r.1.val,r.2)
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let mR (r : Ret) := m (ιR r)
    let I₂ : Y.IdealSheafData := ⨅ r, (mR r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((mR r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
      ∀ (R₀ : ℝ) (aV : I ⊕ J → ℝ) (aH : Ret → ℝ),
        let N := originalFiniteTwoStageRealClass p mR hCart₁ hCart₂ R₀ aV aH
        NativeRetainedRealNef k hdim N →
          OriginalRetainedLinearInequalities p o keep R₀ aV aH := by
  classical
  intro RetJ Ret ιR I₁ Y β₁ π m mR I₂ X β ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let label (j : RetJ) : I ⊕ J := .inr j.val
  have hLabel : Function.Injective label := fun _ _ h => Subtype.ext (Sum.inr.inj h)
  obtain ⟨hbase,hInj,hInt,hNoeth,hFact,hCart₁,hCart₂,ηS,_ηF,hStrict,_hNear,_hOtherPrime⟩ :=
    actual_original_labelled_cluster_prime_total_coordinates p hp label hLabel
      (fun j => o j.val) (fun j => s j.val) (fun j => a j.val) (fun j i => e j.val i)
      (fun j => hKeep j.val) (fun j i f => hCoe j.val i f) (fun j i => hRatio j.val i)
  obtain ⟨_hInt',hProj,_hFact',hdim,_hCart₁',_hCart₂',hPair⟩ :=
    actual_original_finite_two_stage_real_intersection p hp mR hbase hInj
  let _ : IsIntegral X := hInt
  let _ : IsNoetherian X := hNoeth
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX dec R₀ aV aH N hnef
  let _ : DecidableEq (I ⊕ J) := dec
  let v (n : I → ℕ) (w : J → Orders) : I ⊕ J → ℕ := Sum.elim n (fun j => (w j).l)
  let C := originalFiniteTwoStageSignedClass p mR hCart₁ hCart₂
  let B := (classIntersectionForm k hdim).baseChange ℝ
  have hPair' (d : ℤ) (a : I ⊕ J → ℤ) (b : Ret → ℤ) :
      B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C d a b)) =
        R₀*(d : ℝ) - (∑ i, aV i*(a i : ℝ)) - ∑ r, aH r*(b r : ℝ) :=
    hPair R₀ aV aH d a b
  unfold OriginalRetainedLinearInequalities
  refine ⟨?_,?_⟩
  · intro i₀
    let u (i : I ⊕ J) : ℤ := if i=i₀ then -1 else 0
    let t (r : Ret) : ℤ := if label r.1=i₀ then 1 else 0
    have hCP : primeDivisorClass (ηS i₀) = C 0 u t := (hStrict i₀).2
    have hA : (∑ i, aV i * (u i : ℝ)) = -(aV i₀) := by
      unfold u
      simp [mul_ite]
    have h := hPair' 0 u t
    rw [← hCP,hA] at h
    have hN : 0 ≤ B N ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass (ηS i₀))) :=
      hnef (ηS i₀)
    rw [h] at hN
    simp only [Int.cast_zero,mul_zero,zero_sub,neg_neg] at hN
    have hT : (∑ r : Ret, aH r*(t r : ℝ)) =
        ∑ r : Ret, aH r * (if (Sum.inr r.1.val : I ⊕ J)=i₀ then ((1 : ℤ) : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hE : (Sum.inr r.1.val : I ⊕ J)=i₀ <;> simp [t,label,hE]
    have hBound : (∑ r : Ret, aH r*(t r : ℝ)) ≤ aV i₀ := by
      linarith only [hN]
    rw [hT] at hBound
    exact hBound
  · intro b y hSupported d hEffPlane
    have hZero (r : J × Fin 3) (hr : keep r.1 = false) :
        originalClusterNearWeight y r = 0 :=
      nearWeight_zero y r.1 (hSupported r.1 hr) r.2
    obtain ⟨_,_,_hCart₁',_hCart₂',hRep,hRows⟩ :=
      actual_original_cluster_retained_planeSystem p hp o s hs a e hKeep hOther hCoe hRatio
        b (fun j => (y j).l) (originalClusterNearWeight y) d keep hZero
    obtain ⟨M,hM,_hMFrame⟩ := hRep
    obtain ⟨E⟩ := hRows M hM
    obtain ⟨f,hf,hmem⟩ := hEffPlane
    have hOrders : (fun j : J => (⟨(y j).l,originalClusterNearWeight y (j,0),
          originalClusterNearWeight y (j,1),originalClusterNearWeight y (j,2)⟩ : Orders)) = y := by
      funext j
      cases h : y j
      simp [originalClusterNearWeight,h]
    let z : planeSystem p b o d y := ⟨f,hmem⟩
    have hz : z ≠ 0 := fun h => hf (congrArg Subtype.val h)
    have hEq : Nonempty (Γ(M.obj,⊤) ≃ₗ[k] planeSystem p b o d y) := by
      exact (congrArg (fun y' : J → Orders =>
        Nonempty (Γ(M.obj,⊤) ≃ₗ[k] planeSystem p b o d y')) hOrders).mp ⟨E⟩
    obtain ⟨E'⟩ := hEq
    have hNonzero : E'.symm z ≠ 0 := by
      intro h
      exact hz (E'.symm.injective (h.trans (map_zero E'.symm).symm))
    let Ca : LineBundleClass X := C (d : ℤ) (fun i => (v b y i : ℤ))
      (fun r => (originalClusterNearWeight y (ιR r) : ℤ))
    have hCa : mk M = Ca := hM
    change (∑ i, aV i*(v b y i : ℝ)) +
      ∑ r, aH r*(originalClusterNearWeight y (ιR r) : ℝ) ≤ R₀*(d : ℝ)
    exact actual_real_line_pairing_bound k hdim N hnef M (E'.symm z) hNonzero Ca hCa
      (R₀*(d : ℝ)) (∑ i, aV i*(v b y i : ℝ))
      (∑ r, aH r*(originalClusterNearWeight y (ιR r) : ℝ)) (by
        have h := hPair' (d : ℤ) (fun i => (v b y i : ℤ))
          (fun r => (originalClusterNearWeight y (ιR r) : ℤ))
        push_cast at h
        exact h)

end
end BiranII.OriginalClusterRetainedGeometricNef
