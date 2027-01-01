import EPIPaperICommonFirstRankMarkedNodes

/-! I, §7.1. Compatible jets and the two completed branch maps at a node. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {I : Ideal A} {J : Ideal B} {L : Ideal C}

section
/-! I, §7.1. Truncated branches and continuity at all powers of an ideal. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {x y : PowerSeries K} {n m : ℕ}

/-- Equality of the first n coefficients, expressed in the quotient ring. -/
def modX (K : Type u) [Field K] (n : ℕ) := Ideal.Quotient.mk
  (Ideal.span {(X : PowerSeries K) ^ n})

theorem equal_iff : modX K n x = modX K n y ↔ X^n ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem read_iff :
    modX K n x = modX K n y ↔ ∀ i < n, coeff i x = coeff i y := by
  rw [equal_iff,X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]

theorem drop (h : m ≤ n) (e : modX K n x = modX K n y) :
    modX K m x = modX K m y :=
  read_iff.mpr (fun i hi => read_iff.mp e i (hi.trans_le h))

theorem const_eq (h : 0 < n) (e : modX K n x = modX K n y) :
    constantCoeff x = constantCoeff y := by
  simpa only [coeff_zero_eq_constantCoeff] using read_iff.mp e 0 h

theorem all_orders (h : ∀ n, modX K n x = modX K n y) : x = y :=
  PowerSeries.ext (fun i => read_iff.mp (h (i+1)) _ (Nat.lt_succ_self _))

def ContinuousAtIdeal (I : Ideal A) (f : A →+* PowerSeries K) : Prop :=
  ∀ n a, a ∈ I ^ n → X ^ n ∣ f a

theorem ContinuousAtIdeal.same (d : ContinuousAtIdeal I f) {a b : A}
    (h : Ideal.Quotient.mk (I ^ n) a = Ideal.Quotient.mk (I ^ n) b) :
    modX K n (f a) = modX K n (f b) := by
  rw [equal_iff,← map_sub]
  exact d _ _ (Ideal.Quotient.eq.mp h)
end

section
/-! I, §7.1. A compatible element of the completed ring gives a unique formal series on each branch. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {x y : PowerSeries K} {n m : ℕ}
open AdicCompletion

def Represents (I : Ideal A) (f : A →+* PowerSeries K) (u : AdicCompletion I A)
    (y : PowerSeries K) : Prop :=
  ∀ n a, evalₐ I n u = Ideal.Quotient.mk (I ^ n) a → modX K n y = modX K n (f a)

theorem represents_exists (d : ContinuousAtIdeal I f) (u : AdicCompletion I A) :
    ∃ y, Represents I f u y := by
  obtain ⟨a,rfl⟩ := mk_surjective I A u
  refine ⟨PowerSeries.mk (fun i => coeff i (f (a (i+1)))),?_⟩
  intro n t h
  rw [evalₐ_mk] at h
  refine Eq.trans ?_ (d.same h)
  apply read_iff.mpr
  intro i hi
  rw [coeff_mk]
  exact (read_iff.mp (d.same (AdicCompletion.Ideal.mk_eq_mk I hi a)) i
    (Nat.lt_succ_self i)).symm

theorem Represents.unique {u : AdicCompletion I A} (a : Represents I f u x)
    (b : Represents I f u y) : x = y := by
  apply all_orders
  intro n
  obtain ⟨t,h⟩ := Ideal.Quotient.mk_surjective (evalₐ I n u)
  exact (a _ _ h.symm).trans (b _ _ h.symm).symm

theorem Represents.on_ring (d : ContinuousAtIdeal I f) (a : A) :
    Represents I f (algebraMap A (AdicCompletion I A) a) (f a) := by
  intro n t h
  apply d.same
  rw [← h]
  exact (evalₐ_of I n a).symm
end

section
/-! I, §7.1. Ring maps to the power series ring extend along the specified adic completion. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {x y : PowerSeries K} {n m : ℕ}
open AdicCompletion
variable {u v : AdicCompletion I A}

theorem Represents.add (d : ContinuousAtIdeal I f) (a : Represents I f u x) (b : Represents I f v y) :
    Represents I f (u+v) (x+y) := by
  intro n t h
  obtain ⟨r,p⟩ := Ideal.Quotient.mk_surjective (evalₐ I n u)
  obtain ⟨s,q⟩ := Ideal.Quotient.mk_surjective (evalₐ I n v)
  rw [map_add,← p,← q,← map_add] at h
  rw [map_add,a n r p.symm,b n s q.symm,← map_add,← map_add]
  exact d.same h

theorem Represents.mul (d : ContinuousAtIdeal I f) (a : Represents I f u x) (b : Represents I f v y) :
    Represents I f (u*v) (x*y) := by
  intro n t h
  obtain ⟨r,p⟩ := Ideal.Quotient.mk_surjective (evalₐ I n u)
  obtain ⟨s,q⟩ := Ideal.Quotient.mk_surjective (evalₐ I n v)
  rw [map_mul,← p,← q,← map_mul] at h
  rw [map_mul,a n r p.symm,b n s q.symm,← map_mul,← map_mul]
  exact d.same h

def extension (d : ContinuousAtIdeal I f) : AdicCompletion I A →+* PowerSeries K where
  toFun t := (represents_exists d t).choose
  map_add' t s := (represents_exists d _).choose_spec.unique
    (Represents.add d (represents_exists d t).choose_spec (represents_exists d s).choose_spec)
  map_mul' t s := (represents_exists d _).choose_spec.unique
    (Represents.mul d (represents_exists d t).choose_spec (represents_exists d s).choose_spec)
  map_zero' := by
    have h := Represents.on_ring d 0
    rw [_root_.map_zero,_root_.map_zero] at h
    exact (represents_exists d _).choose_spec.unique h
  map_one' := by
    have h := Represents.on_ring d 1
    rw [map_one,map_one] at h
    exact (represents_exists d _).choose_spec.unique h

theorem extension_rep (d : ContinuousAtIdeal I f) (u : AdicCompletion I A) :
    Represents I f u (extension d u) := (represents_exists d u).choose_spec

theorem extension_of (d : ContinuousAtIdeal I f) (a : A) :
    extension d (algebraMap A (AdicCompletion I A) a) = f a :=
  (extension_rep d _).unique (.on_ring d a)
end

section
/-! I, §7.1. Simultaneous limits of the two expansions give a series on the actual quotient by the product of the parameters. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {x y : PowerSeries K} {n m : ℕ}
open AdicCompletion

/-- The exact finite-order test at a pair of identified rational points. -/
structure TwoJets (I : Ideal A) (f g : A →+* PowerSeries K) : Prop where
  value : ∀ a, constantCoeff (f a) = constantCoeff (g a)
  order : ∀ n a, a ∈ I^n ↔ X^n ∣ f a ∧ X^n ∣ g a
  onto : ∀ n (x y : PowerSeries K), constantCoeff x = constantCoeff y →
    ∃ a, modX K n (f a) = modX K n x ∧ modX K n (g a) = modX K n y

namespace TwoJets
variable (d : TwoJets I f g)

include d in
theorem fst : ContinuousAtIdeal I f := fun i a v => ((d.order i a).mp v).1
include d in
theorem snd : ContinuousAtIdeal I g := fun i a v => ((d.order i a).mp v).2

include d in
theorem order_eq (a b : A) :
    Ideal.Quotient.mk (I^n) a = Ideal.Quotient.mk (I^n) b ↔
      modX K n (f a) = modX K n (f b) ∧ modX K n (g a) = modX K n (g b) := by
  rw [Ideal.Quotient.eq,d.order,equal_iff,equal_iff,map_sub,map_sub]

theorem closed_value (t : AdicCompletion I A) :
    constantCoeff (extension d.fst t) = constantCoeff (extension d.snd t) := by
  obtain ⟨r,p⟩ := Ideal.Quotient.mk_surjective (evalₐ I 1 t)
  rw [const_eq zero_lt_one (extension_rep d.fst t _ r p.symm),
    const_eq zero_lt_one (extension_rep d.snd t _ r p.symm),d.value]

def toNode (d : TwoJets I f g) (t : AdicCompletion I A) : SpecialChart K :=
  (simultaneous_lift _ _ (d.closed_value t)).choose

theorem left (t : AdicCompletion I A) : nodeBranch K 0 (d.toNode t) = extension d.fst t :=
  (simultaneous_lift _ _ (d.closed_value t)).choose_spec.1

theorem right (t : AdicCompletion I A) : nodeBranch K 1 (d.toNode t) = extension d.snd t :=
  (simultaneous_lift _ _ (d.closed_value t)).choose_spec.2

end TwoJets
end

end
end EPI.FastChain.Completion
