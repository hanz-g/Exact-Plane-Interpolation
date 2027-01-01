import EPIPaperICommonCompletionPairedNodes

/-! I, §7.1. The two axes, the closed ideals and the convergence of successive corrections. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. The axes of the paired special ring generate the maximal ideal. -/
def axis (K : Type u) [Field K] (i : Fin 2) : SpecialChart K :=
  specialize K (MvPowerSeries.X i)

theorem same_axis (i : Fin 2) : nodeBranch K i (axis K i) = X :=
  MvPowerSeries.killCompl_X (R:=K) (e:=branchEmbedding i) ()

theorem other_axis {i j : Fin 2} (e : i ≠ j) : nodeBranch K i (axis K j) = 0 := by
  rw [axis,nodeBranch_mk]
  apply MvPowerSeries.killCompl_X_eq_zero
  rintro ⟨a,r⟩
  exact e r

theorem axes (K : Type u) [Field K] : axis K 0 * axis K 1 = 0 := by
  apply nodeBranch_ext
  · rw [map_mul,other_axis zero_ne_one,mul_zero,map_zero]
  rw [map_mul,other_axis one_ne_zero,zero_mul,map_zero]

theorem remove_scalar (s : SpecialChart K) (e : constantCoeff (nodeBranch K 0 s) = 0) :
    ∃ a b, s = axis K 0 * a + axis K 1 * b := by
  obtain ⟨p,h⟩ := X_dvd_iff.mpr e
  obtain ⟨q,t⟩ := X_dvd_iff.mpr ((same_constant s).symm.trans e)
  obtain ⟨a,m,_⟩ := simultaneous_lift p (C (constantCoeff p)) (by simp)
  obtain ⟨b,_,n⟩ := simultaneous_lift (C (constantCoeff q)) q (by simp)
  refine ⟨a,b,nodeBranch_ext ?_ ?_⟩
  · rw [map_add,map_mul,map_mul,same_axis,other_axis zero_ne_one,m,h,zero_mul,add_zero]
  rw [map_add,map_mul,map_mul,same_axis,other_axis one_ne_zero,n,t,zero_mul,zero_add]
end

section
/-! I, §7.1. Successive corrections divisible by increasing powers converge in the local topology. -/
variable {t : A} {f : ℕ → A}

theorem telescope (h : ∀ n, t^n ∣ f (n+1) - f n) {a b : ℕ} (e : a ≤ b) :
    t^a ∣ f b - f a := by
  induction b, e using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    simpa only [sub_add_sub_cancel] using
      dvd_add ((pow_dvd_pow t hn).trans (h n)) ih

theorem limit_at [IsPrecomplete I A] (m : t ∈ I) (h : ∀ n, t^n ∣ f (n+1) - f n) :
    ∃ y : A, ∀ n, f n - y ∈ I^n := by
  have v : ∀ {a b : ℕ}, a ≤ b → f a ≡ f b [SMOD I ^ a • (⊤ : Submodule A A)] := by
    intro a b e
    apply SModEq.symm
    rw [SModEq.sub_mem,show I ^ a • (⊤ : Submodule A A) = I ^ a by simp]
    exact Ideal.mem_of_dvd _ (telescope h e) (Ideal.pow_mem_pow m a)
  obtain ⟨y,r⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I A) v
  refine ⟨y,fun n => ?_⟩
  simpa using SModEq.sub_mem.mp (r n)

theorem all_powers [IsHausdorff I A] {y : A} (h : ∀ n : ℕ, y ∈ I ^ n) : y = 0 :=
  IsHausdorff.haus (inferInstance : IsHausdorff I A) y fun n =>
    SModEq.sub_mem.mpr (by simpa using h n)
end

section
/-! I, §7.1. Successive powers converge also in the principal ideal filtration. -/
variable {t : A} {f : ℕ → A} [IsLocalRing A] [IsNoetherianRing A]

theorem closed_ideal (J : Ideal A) {x : A}
    (h : ∀ n, ∃ a ∈ J, x - a ∈ maximalIdeal A ^ n) : x ∈ J := by
  let q := Ideal.Quotient.mk J
  have : IsHausdorff ((maximalIdeal A).map (algebraMap A (A ⧸ J))) (A ⧸ J) :=
    IsHausdorff.map_algebraMap_iff.mpr inferInstance
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply all_powers (I:=(maximalIdeal A).map q)
  intro n
  obtain ⟨a,ha,e⟩ := h n
  rw [← Ideal.map_pow]
  have s := Ideal.mem_map_of_mem q e
  rw [map_sub,show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,sub_zero] at s
  exact s

theorem limit_powers [IsPrecomplete (maximalIdeal A) A]
    (m : t ∈ maximalIdeal A) (h : ∀ n, t^n ∣ f (n+1) - f n) :
    ∃ y : A, ∀ n, t^n ∣ f n - y := by
  obtain ⟨y,v⟩ := limit_at m h
  refine ⟨y,fun n => ?_⟩
  apply Ideal.mem_span_singleton.mp
  apply closed_ideal
  intro i
  refine ⟨f n - f (n+i),Ideal.mem_span_singleton.mpr ?_,?_⟩
  · rw [← neg_sub]
    exact dvd_neg.mpr (telescope h (Nat.le_add_right n i))
  rw [sub_sub_sub_cancel_left]
  exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (v (n+i))
end

end
end EPI.FastChain.Plumbing
