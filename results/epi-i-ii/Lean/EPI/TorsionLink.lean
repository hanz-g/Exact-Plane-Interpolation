import EPI.TorsionColumns

/-! Compatibility of linear combinations and independence for matched pieces of two filtrations. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W]

structure Link (p : Place S K L) (V W : Type*) [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W] where
  rel : V → W → Prop
  zero : rel 0 0
  add : ∀ ⦃v v' w w'⦄, rel v w → rel v' w' → rel (v+v') (w+w')
  sub : ∀ ⦃v v' w w'⦄, rel v w → rel v' w' → rel (v-v') (w-w')
  smul : ∀ ⦃a b v w⦄, Related p a b → rel v w → rel (a • v) (b • w)

namespace Link
variable (R : Link p V W)

def Lifts (U : Submodule K V) (Y : Submodule L W) :=
  ∀ x ∈ U, ∃ y ∈ Y, R.rel x y

def Reflects (U : Submodule K V) (Y : Submodule L W) :=
  ∀ {ι : Type} [Fintype ι] {x : ι → V} {y : ι → W},
    (∀ i, x i ∈ U) → (∀ i, y i ∈ Y) → (∀ i, R.rel (x i) (y i)) → LinearIndependent K x →
    ∀ {v w}, v ∈ U → w ∈ Y → R.rel v w → ∀ l : ι → L, ∑ i, l i • y i = w →
      ∃ k : ι → K, ∑ i, k i • x i = v ∧ ∀ i, Related p (k i) (l i)

theorem sum {ι : Type*} (s : Finset ι) {x : ι → V} {y : ι → W}
    (q : ∀ i ∈ s, R.rel (x i) (y i)) :
    R.rel (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact R.zero
  | @insert i s t ih =>
    rw [sum_insert t,sum_insert t]
    exact R.add (q _ (mem_insert_self _ _)) (ih (fun j k => q j (mem_insert_of_mem k)))

variable {R} {U : Submodule K V} {Y : Submodule L W} {ι : Type} [Fintype ι]
  {x : ι → V} {y : ι → W}

theorem Reflects.independent (r : R.Reflects U Y)
    (a : ∀ i, x i ∈ U) (b : ∀ i, y i ∈ Y) (t : ∀ i, R.rel (x i) (y i))
    (h : LinearIndependent K x) : LinearIndependent L y := by
  rw [Fintype.linearIndependent_iff]
  intro l e i
  by_contra z
  have w : ∑ j, ((l i)⁻¹ * l j) • y j = 0 := by
    simp_rw [mul_smul,← smul_sum,e,smul_zero]
  obtain ⟨k,g,f⟩ := r a b t h (U.zero_mem) (Y.zero_mem) R.zero _ w
  have q := f i
  rw [inv_mul_cancel₀ z,Fintype.linearIndependent_iff.mp h k g i] at q
  exact zero_ne_one (q.unique (.one p))

end Link

end
end EPI.Incidence.Coble.Torsion
