import EPIPaperISexticOriginalCobleActualGammaAConductorComplementCorrection
import EPIPaperISexticOriginalCobleActualGammaAConductorSupport

/-! For the actual prescribed Euler correction the sole extension
checks are at the original twenty branches. No condition is imposed
at any unrelated point or on an abstract curve. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev P := actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)
private abbrev X := Spec (CommRingCat.of (SrcA K))
private abbrev D (e : SrcA K) : (X K).Opens := PrimeSpectrum.basicOpen e
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev η := literalRatPointSource K

abbrev originalCobleActualGammaA_finite_correction_value (a : SrcA K) : RatFunc K :=
  η K a / (η K (P K))^2 - originalCobleActualEulerThreePoleRational K

theorem originalCobleActualGammaA_finite_correction_of_named_branches
    (a : SrcA K) (hP : P K ≠ 0)
    (hBranch : ∀ j : ActualE0BranchIndex, ∃ (d : SrcA K) (hd : d ≠ 0),
      originalCobleActualABranchPrime K j ∈ D K d ∧
      ∃ z : Γ((D K d).toScheme,⊤),
        (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K d hd).appTop z) =
          originalCobleActualGammaA_finite_correction_value K a) :
    ∃ e : SrcA K, η K e = originalCobleActualGammaA_finite_correction_value K a := by
  apply originalCobleActualGammaA_all_local_rational_reads_yield_coefficient
  intro q
  by_cases h : q ∈ D K (P K)
  · obtain ⟨z,hz⟩ := originalCobleActualGammaA_correction_on_conductor_complement K a hP
    exact ⟨P K,hP,h,z,hz⟩
  · have hm : P K ∈ q.asIdeal := not_not.mp (fun z => h ((PrimeSpectrum.mem_basicOpen (P K) q).mpr z))
    obtain ⟨j,rfl⟩ := (originalCobleActualGammaA_conductor_support_exact K q).mp hm
    exact hBranch j

end EPIPaperISexticProj.E0AlgebraicSpecialization
