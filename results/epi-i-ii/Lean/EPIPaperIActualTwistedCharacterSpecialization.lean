import EPIPaperIActualTwistedSpecialNodeBranches
import EPIPaperIActualTwistedCyclicAction
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Actual tame characters on the original completed regular chart
commute with its literal π=xw specialization, without a choice of
branch lift or of a line-bundle generator. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp

variable {K : Type*} [Field K]

theorem cyclic_branch_naturality (ξ : K) (i : Fin 2)
    (f : CompletedChart K) :
    branch K i (cyclicAction ξ f) =
      PowerSeries.rescale (cyclicScalars ξ i) (branch K i f) := by
  apply PowerSeries.ext
  intro n
  rw [branch_coeff, cyclicAction_coeff, PowerSeries.coeff_rescale, branch_coeff]
  fin_cases i <;> simp [cyclicScalars]

theorem cyclic_parameter_invariant {ξ : K} {m : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) :
    cyclicAction ξ (parameter K) = parameter K := by
  apply (cyclic_invariant_coefficients h hm _).mpr
  intro d hd
  rw [parameter_monomial]
  apply MvPowerSeries.coeff_monomial_ne
  intro e
  subst d
  exact hd (by simp [nodeIndex])

private theorem parameter_ne_zero :
    parameter K ≠ 0 := by
  intro e
  have c := congrArg (fun s : CompletedChart K => MvPowerSeries.coeff nodeIndex s) e
  rw [parameter_monomial, MvPowerSeries.coeff_monomial_same, map_zero] at c
  exact one_ne_zero c

private theorem coefficient_weight_of_nonzero {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (d : Fin 2 →₀ ℕ)
    {a : K} (ha : a ≠ 0)
    (e : (ξ ^ d 0 * (ξ⁻¹) ^ d 1) * a = ξ ^ r * a) :
    d 0 % m = (d 1 + r) % m := by
  have eq' := mul_right_cancel₀ ha e
  have ez := congrArg (fun t : K => t * ξ ^ d 1) eq'
  have hz := pow_ne_zero (d 1) (h.ne_zero hm)
  rw [mul_assoc, inv_pow, inv_mul_cancel₀ hz, mul_one, ← pow_add, add_comm r (d 1)] at ez
  have cc := (h.isOfFinOrder hm).pow_inj_mod.mp ez
  simpa only [← h.eq_orderOf] using cc

theorem character_projection_branch {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (f : CompletedChart K) (i : Fin 2)
    (he : PowerSeries.rescale (cyclicScalars ξ i) (branch K i f) =
      ξ ^ r • branch K i f) :
    branch K i (characterProject m r f) = branch K i f := by
  apply PowerSeries.ext
  intro n
  rw [branch_coeff, characterProject_coeff, branch_coeff]
  let d : Fin 2 →₀ ℕ := Finsupp.single i n
  change (if d 0 % m = (d 1+r) % m then MvPowerSeries.coeff d f else 0) =
    MvPowerSeries.coeff d f
  by_cases hd : d 0 % m = (d 1+r) % m
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd]
    symm
    by_contra! hn
    have c := congrArg (fun q : PowerSeries K => PowerSeries.coeff n q) he
    rw [← cyclic_branch_naturality, branch_coeff, cyclicAction_coeff,
      PowerSeries.coeff_smul, smul_eq_mul, branch_coeff] at c
    exact hd (coefficient_weight_of_nonzero h hm d hn c)

/-- All actual special branch pairs of one character lift to that same
character of the actual regular completed chart. -/
theorem character_specialization_surjective {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (a b : PowerSeries K) :
    (∃ f : CompletedChart K,
      cyclicAction ξ f = ξ ^ r • f ∧ branch K 0 f = a ∧ branch K 1 f = b) ↔
      PowerSeries.rescale ξ a = ξ ^ r • a ∧
      PowerSeries.rescale ξ⁻¹ b = ξ ^ r • b ∧
      a.constantCoeff = b.constantCoeff := by
  constructor
  · rintro ⟨f,hf,ha,hb⟩
    have e0 := cyclic_branch_naturality ξ 0 f
    have e1 := cyclic_branch_naturality ξ 1 f
    rw [hf, map_smul, ha] at e0
    rw [hf, map_smul, hb] at e1
    have hmem : (a,b) ∈ Set.range (specialBranches K) := by
      refine ⟨Ideal.Quotient.mk _ f,?_⟩
      rw [specialBranches_mk, ha, hb]
    rw [specialBranches_range] at hmem
    exact ⟨by simpa [cyclicScalars] using e0.symm,
      by simpa [cyclicScalars] using e1.symm,hmem⟩
  · rintro ⟨ha,hb,hc⟩
    have hmem : (a,b) ∈ Set.range (specialBranches K) := by
      rw [specialBranches_range]
      exact hc
    obtain ⟨q,hq⟩ := hmem
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [specialBranches_mk] at hq
    have e0 : branch K 0 f = a := congrArg Prod.fst hq
    have e1 : branch K 1 f = b := congrArg Prod.snd hq
    have h0 : PowerSeries.rescale (cyclicScalars ξ 0) (branch K 0 f) =
        ξ ^ r • branch K 0 f := by
      simpa [cyclicScalars, e0] using ha
    have h1 : PowerSeries.rescale (cyclicScalars ξ 1) (branch K 1 f) =
        ξ ^ r • branch K 1 f := by
      simpa [cyclicScalars, e1] using hb
    exact ⟨characterProject m r f,characterProject_eigen h hm f,
      (character_projection_branch h hm f 0 h0).trans e0,
      (character_projection_branch h hm f 1 h1).trans e1⟩

/-- The kernel of the residual branch cut on a character is exactly the
same character multiplied by the actual uniformizing parameter. -/
theorem character_specialization_kernel {ξ : K} {m r : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (f : CompletedChart K)
    (hf : cyclicAction ξ f = ξ ^ r • f) :
    (branch K 0 f = 0 ∧ branch K 1 f = 0) ↔
      ∃ g : CompletedChart K, cyclicAction ξ g = ξ ^ r • g ∧ f = parameter K * g := by
  constructor
  · rintro ⟨h0,h1⟩
    have hz : f ∈ RingHom.ker (branches K) := by
      apply RingHom.mem_ker.mpr
      change (branch K 0 f,branch K 1 f) = (0,0)
      rw [h0,h1]
    rw [branch_pair_ker, Ideal.mem_span_singleton] at hz
    obtain ⟨g,hg⟩ := hz
    refine ⟨g,?_,hg⟩
    apply mul_left_cancel₀ (parameter_ne_zero (K:=K))
    calc
      parameter K * cyclicAction ξ g =
          cyclicAction ξ (parameter K * g) := by
            rw [map_mul, cyclic_parameter_invariant h hm]
      _ = ξ ^ r • (parameter K * g) := by rw [← hg,hf]
      _ = parameter K * (ξ ^ r • g) := (mul_smul_comm _ _ _).symm
  · rintro ⟨g,_,rfl⟩
    simp only [map_mul, parameter_branch_zero, zero_mul, and_self]

end
end EPI.Incidence.Coble.TwistedNode
