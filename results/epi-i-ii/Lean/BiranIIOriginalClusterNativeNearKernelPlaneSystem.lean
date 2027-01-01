import BiranIIOriginalClusterNativeNearJetReadback
import BiranIIOriginalFiniteFirstCanonicalPolynomialReadback
import BiranIINativeWeightedLineKernel

/-! The actual first weighted Γ has its canonical polynomial
coefficients, not a rank-equivalent replacement. On the exact
original near roster the actual native tuple kernel is thereby
identified with the original bounded planeSystem. -/
namespace BiranII.OriginalClusterNativeNearKernelPlaneSystem
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra


open BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.NativeClosedLineDiagram
open EPI.PolynomialJet

-- Fix the named base before expanding ReadAt. This avoids repeatedly
-- reducing the Proj presentation of the plane under each pullback.
omit [CharZero k] in
private theorem read_as_weighted {ι : Type w} [Fintype ι] (p : ι → k × k) (hp : Function.Injective p)
    (n : ι → ℕ) (D : ℕ) :
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let H := originalFiniteProjectiveExceptionalWeight p n
    let D₀ := Proj.twistingSheaf (grade k) (D : ℤ)
    let Q := (Scheme.Modules.pullback β).obj D₀
    let L := originalFiniteProjectiveWeightedLine p n D
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨originalGlobalFirstGround p⟩
    ∃ E : Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1)),
      ∀ σ : Γ(L,⊤), (nativeIdealLineMultiplication H Q).app ⊤ σ =
        ((pullbackPushforwardAdjunction β).unit.app D₀).app ⊤
          (Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤ (formsOfJetCoefficients D (E σ).val)) :=
  (show ReadAt (Y := originalPlane k) (Proj.toSpecCoeff (grade k))
    (fun j => originalPointX₀ (p j).1 (p j).2) (Proj.twistingSheaf (grade k) (D : ℤ)) n p D
    (fun c => Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤ (formsOfJetCoefficients D c)) from
      actual_original_finite_first_canonical_polynomial_readback p hp n D)

omit [Fintype I] [Fintype J] in
/-- Linear part of the comparison. The polynomial attached to a first section
is fixed before imposing any of the infinitely near equations. -/
private theorem plane_of_first {U : Type*} [AddCommGroup U] [Module k U]
    (p : I ⊕ J → k × k) (o : J → Cluster k) (n : I → ℕ) (nV : J → ℕ)
    (nH : J × Fin 3 → ℤ) (D : ℕ) (N : Submodule k U)
    (E : U ≃ₗ[k] LinearMap.ker (BiranII.atSites (Sum.elim n nV) p (D+1))) :
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    (∀ σ, σ ∈ N ↔ ∀ j, withOrders (o j) (p (.inr j)) (w j) (polynomial k (D+1) (E σ).val)) →
    Nonempty (N ≃ₗ[k] planeSystem p n o D w) := by
  intro w hTuple
  let n₁ : I ⊕ J → ℕ := Sum.elim n nV
  let φ : U →ₗ[k] R k :=
    (polynomial k (D+1)).comp ((LinearMap.ker (BiranII.atSites n₁ p (D+1))).subtype.comp E.toLinearMap)
  have hφ : Function.Injective φ := fun a b h =>
    E.injective (Subtype.ext ((polynomial_injective k (D+1)) h))
  have hProper (σ : U) (r : I ⊕ J) : φ σ ∈ markedIdeal (p r) ^ n₁ r :=
    (atSites_iff_ideal (E σ).val n₁ p).mp (LinearMap.mem_ker.mp (E σ).property) r
  have hSystem (σ : U) : σ ∈ N ↔ φ σ ∈ planeSystem p n o D w := by
    rw [mem_planeSystem,hTuple]
    exact ⟨fun h => ⟨polynomial_degree (E σ).val,fun r => hProper σ (.inl r),h⟩,fun h => h.2.2⟩
  let ψ : N →ₗ[k] planeSystem p n o D w :=
    (φ.comp N.subtype).codRestrict (planeSystem p n o D w)
      (fun x => (hSystem x.val).mp x.property)
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      exact Subtype.ext (hφ (congrArg Subtype.val h))
    · intro f
      have hf := (mem_planeSystem p n o D w f.val).mp f.property
      have hr : f.val ∈ LinearMap.range (polynomial k (D+1)) := by
        rw [polynomial_range, MvPolynomial.mem_restrictTotalDegree]
        exact hf.1
      obtain ⟨c,hc⟩ := hr
      have hcProper : BiranII.atSites n₁ p (D+1) c = 0 := by
        apply (atSites_iff_ideal c n₁ p).mpr
        intro r
        rw [hc]
        cases r with
        | inl b => exact hf.2.1 b
        | inr j => exact (hf.2.2 j).1
      let z : LinearMap.ker (BiranII.atSites n₁ p (D+1)) :=
        ⟨c,LinearMap.mem_ker.mpr hcProper⟩
      let σ := E.symm z
      have hσ : φ σ = f.val := by
        change polynomial k (D+1) (E (E.symm z)).val = f.val
        rw [E.apply_symm_apply]
        exact hc
      have hσker : σ ∈ N := by
        apply (hSystem σ).mpr
        rw [hσ]
        exact f.property
      exact ⟨⟨σ,hσker⟩,Subtype.ext hσ⟩
  exact ⟨LinearEquiv.ofBijective ψ hψ⟩

omit [CharZero k] in
private theorem triple_vanish {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (m : J × Fin 3 → X.IdealSheafData) (v : J × Fin 3 → ℕ) (L : X.Modules)
    (σ : Γ(L,⊤)) :
    σ ∈ LinearMap.ker (nativeGroundWeightedTupleEval k Finset.univ m v L) ↔
    ∀ j, (nativePushPullLineUnit (m (j,0)^v (j,0)).subschemeι L).app ⊤ σ = 0 ∧
      (nativePushPullLineUnit (m (j,1)^v (j,1)).subschemeι L).app ⊤ σ = 0 ∧
      (nativePushPullLineUnit (m (j,2)^v (j,2)).subschemeι L).app ⊤ σ = 0 := by
  classical
  rw [LinearMap.mem_ker]
  constructor
  · intro h j
    have H (i : Fin 3) :=
      congrFun h (⟨(j,i),Finset.mem_univ (j,i)⟩ : (Finset.univ : Finset (J × Fin 3)))
    exact ⟨H 0,H 1,H 2⟩
  · intro h
    funext r
    rcases r with ⟨⟨j,i⟩,_⟩
    fin_cases i
    · exact (h j).1
    · exact (h j).2.1
    · exact (h j).2.2

/-- The exact original native near tuple kernel, transported to its
same-degree original planeSystem. Every proper order is recovered
from the same actual first canonical Γ; no rank equality is assumed. -/
theorem actual_original_cluster_native_near_kernel_planeSystem
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k) (hs : ∀ j, s j ≠ 0)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hOther : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b))
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (D : ℕ) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let Y := (originalFiniteProjectiveCenter p).blowup
    let L := originalFiniteProjectiveWeightedLine p n₁ D
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let v (r : J × Fin 3) := (nH r).toNat
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun r => (m r).ker) v L
    Nonempty (LinearMap.ker T ≃ₗ[k] planeSystem p n o D w) := by
  classical
  intro n₁ w Y L ovY m v T
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  obtain ⟨E,hE⟩ := read_as_weighted p hp n₁ D
  refine plane_of_first p o n nV nH D (LinearMap.ker T) E ?_
  intro σ
  refine (triple_vanish (k:=k) (fun r => (m r).ker) v L σ).trans (forall_congr' ?_)
  intro j
  let F := formsOfJetCoefficients D (E σ).val
  have hD : TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val = polynomial k (D+1) (E σ).val :=
    congrArg (fun z : BoundedPlane k D => z.val)
      ((homogeneousChartEquiv k D).apply_symm_apply (bounded k D (E σ).val))
  have hOrder : TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val ∈
      markedIdeal (p (.inr j))^n₁ (.inr j) := by
    rw [hD]
    exact (atSites_iff_ideal (E σ).val n₁ p).mp (LinearMap.mem_ker.mp (E σ).property) (.inr j)
  rw [← hD]
  exact (actual_original_cluster_native_near_jet_readback p (.inr j) (s j) (hs j)
    (hKeep j) (hOther j) (a j) (e j) (hCoe j) n₁ D (o j)
    (v (j,0)) (v (j,1)) (v (j,2)) F σ hOrder (hE σ)).symm

end
end BiranII.OriginalClusterNativeNearKernelPlaneSystem
