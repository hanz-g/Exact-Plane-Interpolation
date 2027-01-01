import EPI.MatchPowerJet

/-! Exact quotient formulation of Paper II, Lemma 9.3. The existing Taylor / power bases do the
jet calculation; this file identifies the ranks in the actual two fixed quotients with the two
stated annihilator images, including arbitrary jet count (orders beyond the degree are zero). -/
namespace EPI.Matching
open Module LinearMap Filter BiranII EPI.Leading EPIOneMarkedRees
set_option autoImplicit false
noncomputable section

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

private theorem projected_dual_rank [FiniteDimensional K M] [FiniteDimensional K N]
    (P : M →ₗ[K] N) (A : Submodule K (Dual K M)) :
    finrank K (range (A.mkQ.comp P.dualMap)) = finrank K (A.dualCoannihilator.map P) := by
  have he : Function.Surjective (Dual.eval K M) := (Module.evalEquiv K M).surjective
  have hA : A.dualCoannihilator.map (Dual.eval K M) = A.dualAnnihilator :=
    Submodule.map_comap_eq_of_surjective he _
  rw [← finrank_range_dualMap_eq_finrank_range (A.mkQ.comp P.dualMap),
    ← dualMap_comp_dualMap P.dualMap A.mkQ, range_comp, A.range_dualMap_mkQ_eq, ← hA, ← Submodule.map_comp, Dual.eval_naturality,
    Submodule.map_comp]
  exact (Module.evalEquiv K N).finrank_map_eq _

private theorem projected_rank (Q : M →ₗ[K] N) (B : Submodule K N) :
    finrank K (range (B.mkQ.comp Q)) = finrank K (B.dualAnnihilator.map Q.dualMap) := by
  rw [← finrank_range_dualMap_eq_finrank_range (B.mkQ.comp Q),
    ← dualMap_comp_dualMap Q B.mkQ, range_comp, B.range_dualMap_mkQ_eq]

private theorem projected_basis_prefix_rank [CharZero K] [FiniteDimensional K N]
    {n : ℕ} (b : Basis (Fin n) K M) (f : M →ₗ[K] N) (a : ℕ) :
    ∀ᶠ p : K in cofinite,
      finrank K (vectors K (fun i : Fin (min a n) =>
        f (jet (fun j => b j) p (i.castLE (min_le_right a n))))) =
      min a (finrank K (range f)) := by
  let : FiniteDimensional K M := Module.Finite.of_basis b
  have hdim : finrank K (range f) ≤ n := by
    have h := LinearMap.finrank_range_le f
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at h
  filter_upwards [jet_growth (fun i => f (b i)) (min_le_right a n)
    (⊥ : Submodule K N)] with p h
  simp only [finrank_bot, zero_add] at h
  let V : Submodule K N := vectors K (initial (fun i => f (b i)) p (min_le_right a n))
  let W : Submodule K N := vectors K (fun i => f (b i))
  change finrank K (↥((⊥ : Submodule K N) ⊔ V)) =
    min (min a n) (finrank K (↥((⊥ : Submodule K N) ⊔ W))) at h
  have hL : ((⊥ : Submodule K N) ⊔ V) = V := bot_sup_eq V
  have hR : ((⊥ : Submodule K N) ⊔ W) = f.range :=
    (bot_sup_eq W).trans (vectors_apply b f)
  have hRank : finrank K V = min (min a n) (finrank K f.range) := by
    calc
      finrank K V = finrank K (↥((⊥ : Submodule K N) ⊔ V)) :=
        (congrArg (fun L : Submodule K N => finrank K L) hL).symm
      _ = min (min a n) (finrank K (↥((⊥ : Submodule K N) ⊔ W))) := h
      _ = _ := congrArg (fun L : Submodule K N => min (min a n) (finrank K L)) hR
  rw [min_assoc, min_eq_right hdim] at hRank
  have hJet : V = vectors K (fun i : Fin (min a n) =>
      f (jet (fun j => b j) p (i.castLE (min_le_right a n)))) :=
    congrArg (fun v : Fin (min a n) → N => vectors K v)
      (funext fun i => jet_map f (fun j => b j) p (i.castLE (min_le_right a n)))
  exact (congrArg (fun L : Submodule K N => finrank K L) hJet).symm.trans hRank

variable {j l : ℕ}

/-- The actual Hasse jet of the restriction; no independently chosen frame
or coefficient list. -/
theorem quotient_paper_input_jet (P : M →ₗ[K] forms K j)
    (p : K) (s : Fin (j+1)) (x : M) :
    P.dualMap (jet (fun i => (chart K j).dualBasis i) p s) x =
      shift p (j+1) (coordinates K j (P x)) s := by
  change jet (fun i => (chart K j).dualBasis i) p s (P x) = _
  rw [jet_pair]
  have h : (fun i => (chart K j).dualBasis i (P x)) = coordinates K j (P x) :=
    funext fun i => chart_dual i (P x)
  exact congrArg (fun f : Fin (j+1) → K => shift p (j+1) f s) h

variable [CharZero K]

/-- The same actual moving linear form has the stated output jets. -/
theorem quotient_paper_output_jet (p : K) (s : Fin (l+1)) :
    (jet (fun i => powerBasis K l i) p s).val =
      (weight K s : K) • monomialAt p s.rev :=
  power_jet p s

/-- Paper II 9.3: the two actual fixed quotients simultaneously have the
prescribed ranks. Truncation by min uses exactly the nonzero-degree part
of the first a Hasse derivatives, so no hypothesis a ≤ j+1,l+1 is imposed. -/
theorem quotient_paper_initial_jets
    [FiniteDimensional K M] [FiniteDimensional K N]
    (P : M →ₗ[K] forms K j) (Q : forms K l →ₗ[K] N)
    (A : Submodule K (Dual K M)) (B : Submodule K N) (a : ℕ) :
    ∀ᶠ p : K in cofinite,
      finrank K (vectors K (fun i : Fin (min a (j+1)) =>
        A.mkQ (P.dualMap (jet (fun s => (chart K j).dualBasis s) p
          (i.castLE (min_le_right a (j+1))))))) =
          min a (finrank K (A.dualCoannihilator.map P)) ∧
      finrank K (vectors K (fun i : Fin (min a (l+1)) =>
        B.mkQ (Q (jet (fun s => powerBasis K l s) p
          (i.castLE (min_le_right a (l+1))))))) =
          min a (finrank K (B.dualAnnihilator.map Q.dualMap)) := by
  let : FiniteDimensional K (forms K j) := forms_finite K j
  let : FiniteDimensional K (forms K l) := forms_finite K l
  filter_upwards [projected_basis_prefix_rank (chart K j).dualBasis
    (A.mkQ.comp P.dualMap) a, projected_basis_prefix_rank (powerBasis K l)
    (B.mkQ.comp Q) a] with p hp hq
  rw [projected_dual_rank P A] at hp
  rw [projected_rank Q B] at hq
  exact ⟨hp,hq⟩

end
end EPI.Matching
