import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

/-! The actual completed regular twisted node xw=π, after the π-cut.
This is its special node, with the two actual branch homomorphisms
killing the opposite variable. It is not an abstract node predicate. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp

variable (K : Type*) [Field K]

abbrev CompletedChart := MvPowerSeries (Fin 2) K

def branchEmbedding (i : Fin 2) : Unit ↪ Fin 2 :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

def branch (i : Fin 2) : CompletedChart K →ₐ[K] PowerSeries K :=
  MvPowerSeries.killCompl (branchEmbedding i)

theorem branch_coeff (i : Fin 2) (f : CompletedChart K) (n : ℕ) :
    PowerSeries.coeff n (branch K i f) =
      MvPowerSeries.coeff (Finsupp.single i n) f := by
  change MvPowerSeries.coeff (Finsupp.single () n)
      (MvPowerSeries.killCompl (branchEmbedding i) f) = _
  rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_single]
  rfl


def nodeIndex : Fin 2 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1

private theorem nodeIndex_apply (i : Fin 2) : nodeIndex i = 1 := by
  fin_cases i <;> simp [nodeIndex]

def parameter : CompletedChart K := MvPowerSeries.X 0 * MvPowerSeries.X 1

theorem parameter_monomial :
    parameter K = MvPowerSeries.monomial nodeIndex (1 : K) := by
  rw [parameter, MvPowerSeries.X_def, MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial, one_mul]
  rfl

theorem parameter_branch_zero (i : Fin 2) :
    branch K i (parameter K) = 0 := by
  apply PowerSeries.ext
  intro n
  rw [branch_coeff, parameter_monomial, MvPowerSeries.coeff_monomial,
    map_zero]
  have hn : Finsupp.single i n ≠ nodeIndex := by
    intro h
    fin_cases i
    · have e := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp [nodeIndex_apply] at e
    · have e := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      simp [nodeIndex_apply] at e
  exact ite_eq_right hn

def branches : CompletedChart K →+* PowerSeries K × PowerSeries K :=
  (branch K 0).toRingHom.prod (branch K 1).toRingHom

theorem branch_pair_ker :
    RingHom.ker (branches K) = Ideal.span {parameter K} := by
  classical
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have h0 : branch K 0 f = 0 := congrArg Prod.fst h
    have h1 : branch K 1 f = 0 := congrArg Prod.snd h
    let g : CompletedChart K := fun d => MvPowerSeries.coeff (d + nodeIndex) f
    refine ⟨g,?_⟩
    apply MvPowerSeries.ext
    intro d
    rw [parameter_monomial, MvPowerSeries.coeff_monomial_mul]
    by_cases hd : nodeIndex ≤ d
    · rw [ite_eq_left hd, one_mul]
      change MvPowerSeries.coeff d f =
        MvPowerSeries.coeff (d - nodeIndex + nodeIndex) f
      rw [tsub_add_cancel_of_le hd]
    · rw [ite_eq_right hd]
      have hz : d 0 = 0 ∨ d 1 = 0 := by
        by_contra! hn
        apply hd
        apply Finsupp.le_def.mpr
        intro i
        rw [nodeIndex_apply]
        fin_cases i
        · exact Nat.one_le_iff_ne_zero.mpr hn.1
        · exact Nat.one_le_iff_ne_zero.mpr hn.2
      rcases hz with hz | hz
      · have de : d = Finsupp.single 1 (d 1) := by
          ext i
          fin_cases i <;> simp [hz]
        rw [de, ← branch_coeff, h1, map_zero]
      · have de : d = Finsupp.single 0 (d 0) := by
          ext i
          fin_cases i <;> simp [hz]
        rw [de, ← branch_coeff, h0, map_zero]
  · rintro ⟨g,rfl⟩
    change (branch K 0 (parameter K * g), branch K 1 (parameter K * g)) = (0,0)
    simp only [map_mul, parameter_branch_zero, zero_mul]

/-- The actual residual completed branch pair, with the shared closed-node coefficient. -/
def specialBranches :
    CompletedChart K ⧸ Ideal.span {parameter K} →+* PowerSeries K × PowerSeries K :=
  Ideal.Quotient.lift _ (branches K) (fun f hf =>
    RingHom.mem_ker.mp (by rwa [branch_pair_ker K]))

theorem specialBranches_mk (f : CompletedChart K) :
    specialBranches K (Ideal.Quotient.mk (Ideal.span {parameter K}) f) =
      (branch K 0 f, branch K 1 f) := rfl

theorem specialBranches_injective : Function.Injective (specialBranches K) := by
  intro p q h
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Ideal.Quotient.eq.mpr
  rw [← branch_pair_ker K, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact h

theorem specialBranches_range :
    Set.range (specialBranches K) =
      {p : PowerSeries K × PowerSeries K |
        p.1.constantCoeff = p.2.constantCoeff} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
    change (branch K 0 f).constantCoeff = (branch K 1 f).constantCoeff
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, branch_coeff, branch_coeff,
      Finsupp.single_zero, Finsupp.single_zero]
  · intro h
    change p.1.constantCoeff = p.2.constantCoeff at h
    let f : CompletedChart K := fun d =>
      if d 1 = 0 then PowerSeries.coeff (d 0) p.1
      else if d 0 = 0 then PowerSeries.coeff (d 1) p.2 else 0
    refine ⟨Ideal.Quotient.mk _ f,?_⟩
    rw [specialBranches_mk]
    apply Prod.ext
    · apply PowerSeries.ext
      intro n
      rw [branch_coeff, MvPowerSeries.coeff_apply]
      change (if (Finsupp.single 0 n : Fin 2 →₀ ℕ) 1 = 0 then
        PowerSeries.coeff ((Finsupp.single 0 n : Fin 2 →₀ ℕ) 0) p.1
        else if (Finsupp.single 0 n : Fin 2 →₀ ℕ) 0 = 0 then
          PowerSeries.coeff ((Finsupp.single 0 n : Fin 2 →₀ ℕ) 1) p.2 else 0) =
          PowerSeries.coeff n p.1
      simp
    · apply PowerSeries.ext
      intro n
      rw [branch_coeff, MvPowerSeries.coeff_apply]
      change (if (Finsupp.single 1 n : Fin 2 →₀ ℕ) 1 = 0 then
        PowerSeries.coeff ((Finsupp.single 1 n : Fin 2 →₀ ℕ) 0) p.1
        else if (Finsupp.single 1 n : Fin 2 →₀ ℕ) 0 = 0 then
          PowerSeries.coeff ((Finsupp.single 1 n : Fin 2 →₀ ℕ) 1) p.2 else 0) =
          PowerSeries.coeff n p.2
      by_cases hn : n = 0
      · subst n
        simpa only [Finsupp.single_zero, Finsupp.zero_apply, ite_true,
          PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
      · simp [hn]

end
end EPI.Incidence.Coble.TwistedNode
