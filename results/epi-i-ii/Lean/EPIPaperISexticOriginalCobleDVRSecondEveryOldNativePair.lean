import EPIPaperISexticOriginalCobleDVRSecondCentreEveryOldRegularPair
import EPIPaperISexticOriginalCobleDVRFirstGluedIntegral
import EPIPaperICobleSecondBlowupRelationSaturation

/-! Use the exact native Rees indices for the same regular pair near
every point of the original old fibre. The opposite regular order is
an algebraic consequence in the actual affine domain. The nonzero g
claim uses the old fibre quotient, with the original point proving
its nontriviality, and does not assume smoothness or a selected mark. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRSecondCenter_nativePair_every_old_point
    (x : OriginalCobleGluedOldArm K) :
    ∃ U : (originalCobleDVRFirstGlued K v).affineOpens,
      originalCobleDVROldToFirst K v x ∈ U.val ∧
      let A := Γ(originalCobleDVRFirstGlued K v,U.val)
      let I := (originalCobleDVRSecondCenter K v).ideal U
      IsDomain A ∧
      ∃ tτ tg : actualReesIndex I,
        tτ.val = originalCobleDVRSecondAffineTau K v U ∧
        I = Ideal.span (insert tτ.val (Set.singleton tg.val)) ∧
        (∀ y : A, tg.val * y ∈ Ideal.span (Set.singleton tτ.val) →
          y ∈ Ideal.span (Set.singleton tτ.val)) ∧
        (∀ y : A, tτ.val * y ∈ Ideal.span (Set.singleton tg.val) →
          y ∈ Ideal.span (Set.singleton tg.val)) := by
  obtain ⟨U,hx,g,hI,hτ,hreg⟩ :=
    originalCobleDVRSecondCenter_regular_pair_every_old_point K v x
  let A := Γ(originalCobleDVRFirstGlued K v,U.val)
  let I := (originalCobleDVRSecondCenter K v).ideal U
  let τ := originalCobleDVRSecondAffineTau K v U
  let V := originalCobleDVRSecondAffineOldOpen K v U
  let r := originalCobleDVRSecondAffineReduction K v U
  have hD : IsDomain A := originalCobleDVRFirst_nonempty_affine_sections_domain K v U _ hx
  let _ : IsDomain A := hD
  have hxV : x ∈ V.val := hx
  let _ : Nonempty V.val := ⟨⟨x,hxV⟩⟩
  let _ : Nontrivial Γ(OriginalCobleGluedOldArm K,V.val) :=
    Scheme.component_nontrivial (OriginalCobleGluedOldArm K) V.val
  have hτ₀ : τ ≠ 0 := hτ.ne_zero
  have hker : RingHom.ker r = Ideal.span (Set.singleton τ) :=
    originalCobleDVRSecondAffineReduction_kernel K v U
  have hg₀ : g ≠ 0 := by
    intro e
    have hzero : g * (1 : A) ∈ Ideal.span (Set.singleton τ) := by
      rw [e,zero_mul]
      exact (Ideal.span (Set.singleton τ)).zero_mem
    have hOne : (1 : A) ∈ Ideal.span (Set.singleton τ) := hreg 1 hzero
    have hZeroOne : r (1 : A) = 0 := RingHom.mem_ker.mp (hker.symm ▸ hOne)
    exact one_ne_zero ((map_one r).symm.trans hZeroOne)
  have hI₁ : I = Ideal.span (insert τ (Set.singleton g)) := hI
  have hτI : τ ∈ I :=
    (congrArg (fun L : Ideal A => τ ∈ L) hI₁).mpr
      (Ideal.subset_span (Set.mem_insert τ (Set.singleton g)))
  have hgI : g ∈ I :=
    (congrArg (fun L : Ideal A => g ∈ L) hI₁).mpr
      (Ideal.subset_span (Set.mem_insert_of_mem τ (Set.mem_singleton g)))
  let tτ : actualReesIndex I := ⟨τ,hτI,hτ₀⟩
  let tg : actualReesIndex I := ⟨g,hgI,hg₀⟩
  exact ⟨U,hx,hD,tτ,tg,rfl,hI₁,hreg,tau_regular_mod_seam τ g hτ₀ hreg⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
