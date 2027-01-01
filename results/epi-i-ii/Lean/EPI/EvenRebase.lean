import EPI.EvenCorners

/-! Moving only even centers. The ordered active directions and the
original assignments of weights are unchanged. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {I : Type*} (q : I → Cluster K)

abbrev Even (q : I → Cluster K) := {i // (q i).v.core.even = true}

abbrev Arrangement (q : I → Cluster K) := ∀ i : Even q, Choice (q i.val)

def price (i : Even q) := (q i.val).v.core.b

def screens (u : Arrangement q) (i : Even q) :=
  window (u i).a (u i).b (u i).c (u i).d (price q i)

variable [CharZero K] (u : Arrangement q)

def steady (o : Cluster K) : Choice o where
  a := o.a
  b := o.b
  c := o.c
  d := o.d
  general := o.general
  aligned := by
    obtain ⟨p,x,y,z,g⟩ := (Conic.directions o.v o.general).exists
    exact ⟨p,x,y,z,g,g⟩

def atCenter (i : I) : Choice (q i) :=
  if h : (q i).v.core.even = true then u ⟨i,h⟩ else steady (q i)

def rebase (i : I) := (atCenter q u i).asCluster

theorem use_even (i : Even q) : rebase q u i.val = (u i).asCluster := by
  rw [rebase,atCenter,dite_eq_left i.property]

theorem stay_odd (i : Odd q) : rebase q u i.val = q i.val := by
  simp only [rebase,atCenter,i.property.1,Bool.false_eq_true,↓reduceDIte]
  rfl

def loose (o : Cluster K) (j : ℕ) : Submodule K (R K) :=
  if o.v.core.even = true ∧ j = o.v.l then multiple o.fixed (forms K (2*o.v.core.b))
  else o.allowed j

theorem away (i : I) (j : ℕ) (e : ¬ ((q i).v.core.even = true ∧ j = (q i).v.l)) :
    (rebase q u i).allowed j = (q i).loose j := by
  rw [loose,ite_eq_right e]
  apply (atCenter q u i).away
  by_cases h : j = (q i).v.l
  · exact Or.inr (Bool.eq_false_iff.mpr (fun a => e ⟨a,h⟩))
  exact Or.inl h

end Cluster

end
end EPI.Quartet
