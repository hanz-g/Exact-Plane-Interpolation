import EPIPaperICommonPlumbingSmoothing

/-! I, §7.1. Completion of a local homomorphism and approximation modulo powers of the maximal ideal. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. Pass an actual ring map to completions, retaining the value at each finite order. -/
open AdicCompletion
variable {J : Ideal B} {l : A →+* B} (h : I.map l ≤ J)

def reduced (h : I.map l ≤ J) (n : ℕ) : A ⧸ I^n →+* B ⧸ J^n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp l) (fun x hx => by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have e := Ideal.mem_map_of_mem l hx
    rw [Ideal.map_pow] at e
    exact pow_le_pow_left h _ e)

def onApprox (h : I.map l ≤ J) (n : ℕ) : AdicCompletion I A →+* B ⧸ J^n :=
  (reduced h n).comp (evalₐ I n).toRingHom

theorem reduces {m n : ℕ} (e : m ≤ n) :
    (Ideal.Quotient.factorPow J e).comp (onApprox h n) = onApprox h m := by
  apply RingHom.ext
  intro x
  obtain ⟨r,rfl⟩ := mk_surjective I A x
  exact congrArg (reduced h m) (AdicCompletion.Ideal.mk_eq_mk I e r)

def onCompletion (h : I.map l ≤ J) : AdicCompletion I A →+* AdicCompletion J B :=
  liftRingHom J (onApprox h) (reduces h)

theorem reads_reduction (n : ℕ) (x : AdicCompletion I A) :
    evalₐ J n (onCompletion h x) = reduced h n (evalₐ I n x) :=
  evalₐ_liftRingHom _ _ _ _ _

theorem original (x : A) :
    onCompletion h (algebraMap A (AdicCompletion I A) x) =
      algebraMap B (AdicCompletion J B) (l x) := by
  apply ext_evalₐ
  intro n
  rw [reads_reduction]
  change reduced h n (evalₐ I n (of I A x)) = evalₐ J n (of J B (l x))
  rw [evalₐ_of,evalₐ_of]
  rfl
end

section
/-! I, §7.1. Approximate a function in the completed local ring modulo a prescribed power. -/
open AdicCompletion Specialization
variable [IsNoetherianRing A] [IsLocalRing A]

theorem in_power (n : ℕ) (y : formalRing A) :
    y ∈ maximalIdeal (formalRing A) ^ n ↔ evalₐ (maximalIdeal A) n y = 0 := by
  let J := maximalIdeal A
  rw [AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow,
    ← Submodule.restrictScalars_mem A,← Ideal.smul_top_eq_map,
    pow_smul_top_eq_ker_eval J.fg_of_isNoetherianRing,LinearMap.mem_ker]
  have k : (J ^ n • (⊤ : Ideal A)) ≤ J ^ n := by simp
  have v : J ^ n ≤ J ^ n • (⊤ : Ideal A) := by simp
  constructor
  · intro h
    rw [← factor_eval_eq_evalₐ J y k,h,_root_.map_zero]
  intro h
  rw [← factor_evalₐ_eq_eval J y v,h,_root_.map_zero]

theorem near (n : ℕ) (y : formalRing A) :
    ∃ a : A, y - algebraMap A (formalRing A) a ∈ maximalIdeal (formalRing A) ^ n := by
  obtain ⟨a,h⟩ := Ideal.Quotient.mk_surjective (evalₐ (maximalIdeal A) n y)
  exact ⟨a,by rw [in_power,map_sub,sub_eq_zero]; exact h.symm⟩
end

end
end EPI.FastChain.Plumbing
