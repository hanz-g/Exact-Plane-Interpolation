import EPIPaperISexticOriginalCobleDVRSecondGlobalPowerPrincipalChart
import EPIPaperISexticOriginalCobleDVRFirstGluedIntegral
import EPIPaperISexticOriginalCobleDVRFirstEveryOpenTauRegular

/-! Each nonempty affine base of the actual first family yields an
integral original second Rees Proj. Use the actual τ in the same centre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev r (U : (F K v).affineOpens) := originalCobleDVRSecondAffineTau K v U

theorem originalCobleDVRSecondAffineTau_mem_center (U : (F K v).affineOpens) :
    r K v U ∈ J K v U := by
  let ρ := originalCobleDVRSecondAffineReduction K v U
  have ht : r K v U ∈ RingHom.ker ρ := by
    rw [originalCobleDVRSecondAffineReduction_kernel K v U]
    exact Ideal.subset_span (Set.mem_singleton _)
  change r K v U ∈ (originalCobleDVRSecondCenter K v).ideal U
  rw [originalCobleDVRSecondAffineCenter_comap K v U]
  change ρ (r K v U) ∈ (originalCobleStrictTransformIdeal K).ideal (originalCobleDVRSecondAffineOldOpen K v U)
  rw [RingHom.mem_ker.mp ht]
  exact Ideal.zero_mem _

theorem originalCobleDVRSecondNativeAffineRees_integral
    (U : (F K v).affineOpens) (y : F K v) (hy : y ∈ U.val) :
    IsIntegral (OriginalCobleDVRSecondNativeAffineRees K v U) := by
  let A := Γ(F K v,U.val)
  let I := J K v U
  let G := reesAlgebra.grade I
  let _ : IsDomain A := originalCobleDVRFirst_nonempty_affine_sections_domain K v U y hy
  let _ : IsDomain (reesAlgebra I) := inferInstance
  let s : A := r K v U
  have hReg : IsRegular s := originalCobleDVRFirst_everyOpen_tau_regular K v U.val
  have hs : s ≠ 0 := by
    intro hz
    apply (one_ne_zero : (1 : A) ≠ 0)
    apply hReg.left
    simp only [hz,zero_mul]
  let t : actualReesIndex I := ⟨s,originalCobleDVRSecondAffineTau_mem_center K v U,hs⟩
  let a := actualReesMonomial I t
  have ha : a ≠ 0 := by
    intro hz
    have h := congrArg (fun z : reesAlgebra I => z.val) hz
    change Polynomial.monomial 1 s = 0 at h
    exact hs ((Polynomial.monomial_eq_zero_iff s 1).mp h)
  have hga : a ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  have hin : a ∈ HomogeneousIdeal.irrelevant G :=
    HomogeneousIdeal.mem_irrelevant_of_mem G Nat.zero_lt_one hga
  let η : ProjectiveSpectrum G := ⟨⊥,
    by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot,
    fun h => ha (by
      have he : a ∈ (⊥ : HomogeneousIdeal G).toIdeal := h hin
      rw [HomogeneousIdeal.toIdeal_bot] at he
      exact Ideal.mem_bot.mp he)⟩
  let _ : Nonempty (Proj G) := ⟨η⟩
  exact BiranII.nonempty_integral_proj G

end EPIPaperISexticProj.E0AlgebraicSpecialization
