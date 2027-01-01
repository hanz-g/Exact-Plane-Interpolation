import BiranIIOriginalClusterSignedSameLineEndpoints

namespace BiranII.OriginalClusterSignedDegreeRows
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
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem

open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open BiranII.OriginalFiniteTwoStageSignedEuler

open BiranII.OriginalClusterSignedTwoStageCohomology
open BiranII.OriginalClusterSignedUpperEndpoint
open BiranII.OriginalFiniteTwoStageWeightedSignedClass
open BiranII.OriginalClusterActualExceptionalPrimeRoster
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.NativeRealLineSectionIntersection
open BiranII.NativeIsoGroundGlobalSections
open TauCeti.AlgebraicGeometry.Chow
open TopologicalSpace
open BiranII.OriginalClusterSignedSameLineEndpoints

/-! The exact native signed upper/negative endpoints and section-space
readback, with the scheme, class and real pairing held rigid.  The
actual geometry theorem below substitutes the literal original full
second blowup and all its actual marked Cartier divisors. -/
def ActualSignedDegreeRow {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (p : I ⊕ J → k × k) (o : J → Cluster k)
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ)
    (hdim : topologicalKrullDim X ≤ 2) (C : LineBundleClass X)
    (N : ℝ → (I ⊕ J → ℝ) → (J × Fin 3 → ℝ) →
      ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (D : ℕ) (M : InvertibleSheaf X) : Prop :=
  let n₁ : I ⊕ J → ℕ := Sum.elim n nV
  let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
  mk M = C ∧
  HasNativeCofinalFrames M.obj ∧
  Nonempty (Γ(M.obj,⊤) ≃ₗ[k] planeSystem p n o D w) ∧
  (∀ j : ℕ, Module.Finite k (Cohomology M.obj j)) ∧
  (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+2))) ∧
  2 * Scheme.Modules.eulerCharBelow k X M.obj 2 =
    2 * ((D+2).choose 2 : ℤ) -
      (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) - ∑ r, nH r * (nH r+1) ∧
  (∀ (R₀ : ℝ) (aV : I ⊕ J → ℝ) (aH : J × Fin 3 → ℝ),
    (∀ η : CodimensionOnePoint X, 0 ≤
      (classIntersectionForm k hdim).baseChange ℝ (N R₀ aV aH)
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    R₀ * (D : ℝ) - (∑ i, aV i * (n₁ i : ℝ)) - ∑ r, aH r * (nH r : ℝ) < 0 →
    Subsingleton Γ(M.obj,⊤) ∧ Module.finrank k Γ(M.obj,⊤) = 0) ∧
  (EPI.Quartet.Criteria.PlaneNef (EPI.Quartet.Criteria.above n) o
    (EPI.Quartet.Criteria.shiftMarks w (fun _ => true)) (fun _ => true) p →
    EPI.Quartet.Criteria.normSq
      (EPI.Quartet.Criteria.vector (EPI.Quartet.Criteria.above n)
        (EPI.Quartet.Criteria.shiftMarks w (fun _ => true))) < (D+3)^2 →
    (∀ j : ℕ, Subsingleton (Cohomology M.obj (j+1))) ∧
    Module.finrank k Γ(M.obj,⊤) + BiranII.jetLength (EPI.Quartet.Criteria.vector n w) =
      BiranII.tri (D+1) ∧
    Scheme.Modules.eulerCharBelow k X M.obj 2 = (Module.finrank k Γ(M.obj,⊤) : ℤ))

theorem actual_original_cluster_signed_degree_rows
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
    :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let β₁ := I₁.blowupToBase
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((m r).ker.comap β).IsEffectiveCartier),
      let _ : IsIntegral X := hInt
      let _ : IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      ∀ (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ), (∀ r, -1 ≤ nH r) →
      ∃ M : ℕ → InvertibleSheaf X, ∀ D : ℕ,
        ActualSignedDegreeRow p o n nV nH hdim
          (originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (D : ℤ)
            (fun i => ((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ)) nH)
          (originalFiniteTwoStageRealClass p m hCart₁ hCart₂) D (M D) := by
  classical
  intro I₁ Y β₁ π m I₂ X β ovY ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,_hQ,_M,_⟩ :=
    actual_original_cluster_signed_same_line_endpoints p hp o s hs a e hKeep hOther
      hCoe hRatio (fun _ => 0) (fun _ => 0) (fun _ => (0 : ℤ)) (by intro r; omega) 0
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX noethX projX factX n nV nH hn
  let C (D : ℕ) := originalFiniteTwoStageSignedClass p m hCart₁ hCart₂ (D : ℤ)
    (fun i => ((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ)) nH
  let N := originalFiniteTwoStageRealClass p m hCart₁ hCart₂
  have hRows (D : ℕ) : ∃ M : InvertibleSheaf X,
      ActualSignedDegreeRow p o n nV nH hdim (C D) N D M := by
    obtain ⟨_hInt,_hNoeth,_hProj,_hFact,_hdim,_hCart₁,_hCart₂,_hQ,M,_hRaw,
      hClass,hFrames,hSections,hFin,hHigher,hχ,hNeg,hPos⟩ :=
      actual_original_cluster_signed_same_line_endpoints p hp o s hs a e hKeep hOther
        hCoe hRatio n nV nH hn D
    refine ⟨M,?_⟩
    unfold ActualSignedDegreeRow
    exact ⟨hClass,hFrames,hSections,hFin,hHigher,hχ,hNeg,hPos⟩
  choose M hM using hRows
  exact ⟨M,hM⟩

end
end BiranII.OriginalClusterSignedDegreeRows
