import EPI.CriteriaNef
import BiranIIOriginalFiniteFin3OrdinaryVeryGeneralHZero

/-! Native ordinary-plane output of the individual tests in §10.1. A
single actual universal-rank Fin3 blowup works for *every* list satisfying
the existing simultaneous principal-open criterion. The upper estimate
of Corollary 10.3 also reads back on that same native ordinary blowup.
No new rank, degeneration, endpoint estimate, or nef test is assumed or
proved here. -/
namespace BiranII.OriginalNativeIndividualTestsOutput
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPI.Quartet EPI.Quartet.Cluster EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
attribute [local instance] MvPolynomial.gradedAlgebra

/-- All original plane lines live on one actual marked Fin3 surface.
There is no choice of a new tuple as the degree or order list varies. -/
theorem actual_native_simultaneous_criteria_one_VG
    (F : Type u) [Field F] [CharZero F] [Uncountable F]
    (ι : Type v) [Fintype ι] :
    ∃ P : ι → F × F, Function.Injective (fun i => (P i).1) ∧
      Function.Injective P ∧ ActualFin3AllSystems P ∧
        let Out := (originalFiniteProjectiveCenter P).blowup
        let _ : Out.Over (Spec (CommRingCat.of F)) :=
          ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫ Proj.toSpecCoeff (grade F)⟩
        ∀ (n : ι → ℕ), Criteria.Simultaneous F n → ∀ d : ℕ,
          Module.finrank F Γ(originalFiniteProjectiveWeightedLine P n (d : ℤ),⊤) =
            BiranII.tri (d+1) - BiranII.jetLength n := by
  obtain ⟨P,hFirst,hP,hAll⟩ :=
    exists_one_actual_original_Fin3_very_general_all_systems F (ι := ι)
  refine ⟨P,hFirst,hP,hAll,?_⟩
  intro Out ovOut n hSim d
  let _ : Out.Over (Spec (CommRingCat.of F)) := ovOut
  have hExact : BiranII.genericExact F n (d+1) := by
    obtain ⟨f,hf,h⟩ := hSim
    refine ⟨f,hf,?_⟩
    intro p hp
    exact ⟨(h p hp).1,(h p hp).2 (d+1)⟩
  exact (hAll n d).2.2.2 hExact

/-- On every already chosen actual universal-rank ordinary roster,
the native H⁰ obeys the unconditional finite maximum from the original
cluster rows. The right hand side is still the exact polynomial
`best` of §7.2, not an assumed native geometric identification. -/
theorem actual_native_ordinary_cluster_polynomial_bound
    {K : Type u} [Field K] [CharZero K] {F : Type v} [Field F]
    {I : Type w} [Fintype I] {J : Type z} [Fintype J] [DecidableEq J]
    (p : I ⊕ J → K × K) (hp : Function.Injective p)
    (n : I → ℕ) (o : J → Cluster K)
    (P : Labels I J → F × F) (hAll : ActualFin3AllSystems P) :
    let Out := (originalFiniteProjectiveCenter P).blowup
    let _ : Out.Over (Spec (CommRingCat.of F)) :=
      ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫ Proj.toSpecCoeff (grade F)⟩
    ∀ d : ℕ, Module.finrank F Γ(originalFiniteProjectiveWeightedLine P
        (totalWeight n o) (d : ℤ),⊤) ≤
      best p n o d ∅ ∅ := by
  intro Out ovOut d
  let _ : Out.Over (Spec (CommRingCat.of F)) := ovOut
  exact ((hAll (totalWeight n o) d).2.2.1).trans_le (polynomial_bound p n o d hp)

end
end BiranII.OriginalNativeIndividualTestsOutput
