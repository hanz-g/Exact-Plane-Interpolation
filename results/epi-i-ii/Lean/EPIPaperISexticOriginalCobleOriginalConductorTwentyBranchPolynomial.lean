import EPIPaperISexticOriginalCobleConductorGenerator
import EPIPaperISexticOriginalAMarkedPairFibreValues
import EPIPaperISexticOriginalCobleActualEulerCoframeFieldScale
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! Exact normalized image of the ten-point centre on the original
normalization's actual A chart. Its generator is P(X/Z), the product
of the twenty literal normalized branch parameters, not an arbitrary PID generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperISexticProj
open scoped Polynomial BigOperators OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleNormalizedCenterA : Ideal (SrcA K) :=
  (OriginalCobleOldCoordinateCenter K).map
    ((actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K))

theorem originalCobleNormalizedCenterA_mem_iff (b : SrcA K) :
    b ∈ originalCobleNormalizedCenterA K ↔
      ∀ j : ActualE0BranchIndex, originalOrderedABranchRead K j b = 0 := by
  change b ∈ (OriginalCobleOldCoordinateCenter K).map
    ((actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)) ↔ _
  rw [← Ideal.map_map,originalCobleAffineConductor_eq_planeCenter_map,
    originalCobleConductorImage_mem_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩ ⟨j,i⟩
    change a ∈ Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K) at ha
    rw [originalANormalizationAnn,Submodule.mem_finsetInf] at ha
    have hi := ha i (Finset.mem_univ i)
    rw [← originalAMarkedResidue_ker K i] at hi
    have hz : originalAMarkedResidue K i a = 0 := RingHom.mem_ker.mp hi
    cases j
    · exact hz
    · exact (originalANormalization_pairRead K i a).symm.trans hz
  · intro h
    obtain ⟨a,ha⟩ := originalA_exists_image_of_equal_pairs K b
      (fun i => (h (false,i)).trans (h (true,i)).symm)
    refine ⟨a,?_,ha⟩
    change a ∈ Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K)
    rw [originalANormalizationAnn,Submodule.mem_finsetInf]
    intro i _
    rw [← originalAMarkedResidue_ker K i]
    apply RingHom.mem_ker.mpr
    change originalOrderedABranchRead K (false,i) (actualImageFactorRing K a) = 0
    exact (congrArg (originalOrderedABranchRead K (false,i)) ha).trans (h (false,i))

theorem originalCobleNormalizedCenterA_polynomial_comap :
    (originalCobleNormalizedCenterA K).comap (actualAChartXZPolynomial K).toRingHom =
      Ideal.span (Set.singleton (originalCobleEulerAllBranchPolynomial K)) := by
  let a := originalCobleEulerAllBranchParameter K
  let f := fun i : ActualE0BranchIndex => Polynomial.X-Polynomial.C (a i)
  have hi : Function.Injective a :=
    fun _ _ h => twenty_squares K (congrArg (fun z : K => z^2) h)
  ext p
  change actualAChartXZPolynomial K p ∈ originalCobleNormalizedCenterA K ↔
    p ∈ Ideal.span (Set.singleton (originalCobleEulerAllBranchPolynomial K))
  have hSpan : p ∈ Ideal.span (Set.singleton (originalCobleEulerAllBranchPolynomial K)) ↔
      (∏ j : ActualE0BranchIndex, f j) ∣ p :=
    Ideal.mem_span_singleton
  refine (originalCobleNormalizedCenterA_mem_iff K (actualAChartXZPolynomial K p)).trans
    (Iff.trans ?_ hSpan.symm)
  constructor
  · intro hp
    exact Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hi) (fun j =>
      Polynomial.dvd_iff_isRoot.mpr
        ((originalOrderedABranchRead_polynomial K j p).symm.trans (hp j)))
  · intro hp j
    have hdiv : f j ∣ p := (Finset.dvd_prod_of_mem f (Finset.mem_univ j)).trans hp
    exact (originalOrderedABranchRead_polynomial K j p).trans (Polynomial.dvd_iff_isRoot.mp hdiv)

theorem originalCobleNormalizedCenterA_eq_branch_polynomial :
    originalCobleNormalizedCenterA K =
      Ideal.span (Set.singleton
        (actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K))) := by
  let e : Polynomial K ≃+* SrcZ K := (zIso K).toRingEquiv
  let J := originalCobleNormalizedCenterA K
  let φ : SrcZ K →+* SrcA K := zToA K
  let _ : Algebra (SrcZ K) (SrcA K) := φ.toAlgebra
  let _ : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  have eq : J.comap (actualAChartXZPolynomial K).toRingHom = (J.comap φ).comap e.toRingHom := rfl
  have hMap : ((J.comap φ).comap e.toRingHom).map e.toRingHom = J.comap φ :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective (J.comap φ)
  have hLoc : (J.comap φ).map φ = J :=
    IsLocalization.map_under (Submonoid.powers (zCoord K)) (SrcA K) J
  have ht : J.comap φ =
      (Ideal.span (Set.singleton (originalCobleEulerAllBranchPolynomial K))).map e.toRingHom := by
    rw [← originalCobleNormalizedCenterA_polynomial_comap K,eq,hMap]
  have hf : J = (Ideal.span (Set.singleton
      (originalCobleEulerAllBranchPolynomial K))).map (actualAChartXZPolynomial K).toRingHom := by
    calc
      J = (J.comap φ).map φ := hLoc.symm
      _ = ((Ideal.span (Set.singleton (originalCobleEulerAllBranchPolynomial K))).map e.toRingHom).map φ :=
        congrArg (Ideal.map φ) ht
      _ = _ := Ideal.map_map e.toRingHom φ
  let z : Polynomial K →+* SrcA K := (actualAChartXZPolynomial K).toRingHom
  let P := originalCobleEulerAllBranchPolynomial K
  have hSet : z '' Set.singleton P = Set.singleton (z P) := Set.image_singleton
  exact hf.trans ((Ideal.map_span z (Set.singleton P)).trans
    (congrArg (fun X : Set (SrcA K) => Ideal.span X) hSet))

end EPIPaperISexticProj.E0AlgebraicSpecialization
