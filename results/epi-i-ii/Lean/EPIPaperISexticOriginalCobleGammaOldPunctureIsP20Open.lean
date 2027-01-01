import EPIPaperISexticOriginalCobleGammaAOldIdealNativeEquation
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Every punctured point of the true binary normalization avoids P20.
On A this is the actual old exceptional ideal on the physical Γ;
off A the established original binary cover already reads P20. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := Proj (grade K)
private abbrev g := (originalCobleStrictTransformIsoSource K).inv ≫ originalCobleActualStrictTransformInclusion K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev A := originalCobleGammaBinaryNativeAffA K
private abbrev D := Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K)

theorem original_coble_binary_point_over_actual_old_puncture_is_in_P20_open
    (x : S K) (hx : g K x ∈ originalCobleOldDensePuncture K) :
    x ∈ D K := by
  by_cases hA : x ∈ Proj.basicOpen (grade K) (formA K)
  · have hxA : x ∈ (A K).val := (originalCobleGammaBinaryNativeAffA_open K).ge hA
    let I := originalCobleGammaBinaryOldIdeal K
    have hI : I = (J K).comap (g K) :=
      (comap_comp (J K) (originalCobleStrictTransformIsoSource K).inv
        (originalCobleActualStrictTransformInclusion K)).symm
    have hNo : x ∉ I.support := by
      rw [hI,support_comap]
      change g K x ∉ (J K).support
      exact (originalCobleOldExceptional_complement K).ge hx
    let a := originalCobleGammaBinaryNativeAffA_P20 K
    have hz : x ∉ (S K).zeroLocus (U := (A K).val) (I.ideal (A K)) :=
      fun h => hNo ((mem_support_iff_of_mem hxA).mpr h)
    have hzEq : (S K).zeroLocus (U := (A K).val) (I.ideal (A K)) =
        ((S K).basicOpen a : Set (S K))ᶜ := by
      rw [original_Coble_Gamma_binary_A_old_ideal_eq_native_span K,
        Scheme.zeroLocus_span]
      exact Scheme.zeroLocus_singleton (S K) a
    have hu : x ∈ (S K).basicOpen a := by
      rw [hzEq] at hz
      exact not_not.mp hz
    let b := Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K)
    have hRes : (S K).basicOpen a = (A K).val ⊓ (S K).basicOpen b :=
      Scheme.basicOpen_res (S K) b (homOfLE (originalCobleGammaBinaryNativeAffA_le_Z K)).op
    have hRead : (S K).basicOpen b = Proj.basicOpen (grade K) (coordZ K) ⊓ D K := by
      exact (Proj.basicOpen_awayToSection_mk (𝒜 := grade K) (coordZ_grade K) 20
        (originalCobleGammaBranchPolynomialHomogeneous K)
        (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using
          originalCobleGammaBranchPolynomialHomogeneous_grade K)).trans
          (Proj.basicOpen_mul _ _ _)
    have hb₀ : x ∈ (A K).val ⊓ (S K).basicOpen b := hRes.le hu
    have hb₁ : x ∈ (S K).basicOpen b := (Opens.mem_inf.mp hb₀).2
    exact (Opens.mem_inf.mp (hRead.le hb₁)).2
  · have cov : (⨆ q : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X q)) = ⊤ :=
      Proj.iSup_basicOpen_eq_top (grade K) (MvPolynomial.X : Fin 2 → Poly K)
        (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
    obtain ⟨q,hq⟩ := Opens.mem_iSup.mp (cov.ge (Opens.mem_top x))
    fin_cases q
    · rcases originalCobleGammaBinaryCover_infinite_axis K hq with ha | hb
      · exact (hA ha).elim
      · exact hb.2
    · rcases originalCobleGammaBinaryCover_finite_axis K hq with ha | hb
      · exact (hA ha).elim
      · exact hb.2

end EPIPaperISexticProj.E0AlgebraicSpecialization
