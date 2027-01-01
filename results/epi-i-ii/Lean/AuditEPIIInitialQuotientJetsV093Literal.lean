import EPIIInitialQuotientJetsV093

namespace EPI.Matching.LiteralV093
open EPI.Matching Module LinearMap Filter BiranII EPI.Leading EPIOneMarkedRees
set_option autoImplicit false
noncomputable section

variable {K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] {j l : ℕ}

/-- Independent literal: span of the actual quotient of each source
Hasse jet and each output moving-power derivative, for a common p. -/
theorem literal_lemma_nine_three
    (P : M →ₗ[K] forms K j) (Q : forms K l →ₗ[K] N)
    (A : Submodule K (Dual K M)) (B : Submodule K N) (a : ℕ) :
    ∀ᶠ p : K in cofinite,
      finrank K (Submodule.span K (Set.range (fun i : Fin (min a (j+1)) =>
        A.mkQ (P.dualMap (jet (fun s => (chart K j).dualBasis s) p
          (i.castLE (min_le_right a (j+1)))))))) =
          min a (finrank K (A.dualCoannihilator.map P)) ∧
      finrank K (Submodule.span K (Set.range (fun i : Fin (min a (l+1)) =>
        B.mkQ (Q (jet (fun s => powerBasis K l s) p
          (i.castLE (min_le_right a (l+1)))))))) =
          min a (finrank K (B.dualAnnihilator.map Q.dualMap)) :=
  quotient_paper_initial_jets P Q A B a

/-- The common choice persists over every finite list, even with varying
degrees and jet counts. -/
theorem literal_finite_common_directions {ι : Type*} [Finite ι]
    {d e a : ι → ℕ}
    (P : ∀ i, M →ₗ[K] forms K (d i)) (Q : ∀ i, forms K (e i) →ₗ[K] N)
    (A : ι → Submodule K (Dual K M)) (B : ι → Submodule K N) :
    ∀ᶠ p : K in cofinite, ∀ i,
      finrank K (Submodule.span K (Set.range (fun h : Fin (min (a i) (d i+1)) =>
        (A i).mkQ ((P i).dualMap (jet (fun s => (chart K (d i)).dualBasis s) p
          (h.castLE (min_le_right (a i) (d i+1)))))))) =
          min (a i) (finrank K ((A i).dualCoannihilator.map (P i))) ∧
      finrank K (Submodule.span K (Set.range (fun h : Fin (min (a i) (e i+1)) =>
        (B i).mkQ ((Q i) (jet (fun s => powerBasis K (e i) s) p
          (h.castLE (min_le_right (a i) (e i+1)))))))) =
          min (a i) (finrank K ((B i).dualAnnihilator.map (Q i).dualMap)) :=
  eventually_all.mpr fun i => literal_lemma_nine_three (P i) (Q i) (A i) (B i) (a i)

end
end EPI.Matching.LiteralV093
