import EPIPaperICommonThicknessGenericPull
import EPIPaperICommonThicknessFromArcs
import EPIPaperICommonFastModelMarkedNormalization
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-! I, §7.1. Orient the original smoothing by the actual branch ideals on the labelled fibre. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. A reduced transverse cut identifies the two given branch ideals up to switching coordinates. -/
variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    {P Q : Ideal A} {s : A}

omit [IsLocalRing A] in
theorem two_factors {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (t : P ⊓ Q = Ideal.span {a*b}) (u : b ∈ P) (v : a ∈ Q) :
    P = Ideal.span {b} ∧ Q = Ideal.span {a} := by
  constructor
  · refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr u))
    intro x hx
    have m : a*x ∈ P ⊓ Q := ⟨Ideal.mul_mem_left _ a hx,Ideal.mul_mem_right x _ v⟩
    rw [t,Ideal.mem_span_singleton,mul_dvd_mul_iff_left ha] at m
    exact Ideal.mem_span_singleton.mpr m
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v))
  intro x hx
  have m : b*x ∈ P ⊓ Q := ⟨Ideal.mul_mem_right x _ u,Ideal.mul_mem_left _ b hx⟩
  rw [t,Ideal.mem_span_singleton,mul_comm a,mul_dvd_mul_iff_left hb] at m
  exact Ideal.mem_span_singleton.mpr m

/-- Orientation is determined by the two component ideals, independently
of the choice of order of the local parameters in the original smoothing. -/
theorem orient [P.IsPrime] [Q.IsPrime] (t : P ⊓ Q = Ideal.span {s}) (v : s ≠ 0)
    (eqn : ∃ a b, s = a*b ∧ maximalIdeal A = Ideal.span {a,b}) :
    ∃ a b, s = a*b ∧ P = Ideal.span {b} ∧ Q = Ideal.span {a} ∧
      maximalIdeal A = Ideal.span {a,b} := by
  obtain ⟨a,b,rfl,m⟩ := eqn
  have u := left_ne_zero_of_mul v
  have w := right_ne_zero_of_mul v
  have g : a*b ∈ P ⊓ Q := by rw [t]; exact Ideal.mem_span_singleton_self _
  have nx : a ∉ P ⊓ Q := by
    rw [t,Ideal.mem_span_singleton]
    exact fun h => (show b ∈ maximalIdeal _ by rw [m];exact Ideal.subset_span (by simp))
      (isUnit_of_dvd_one ((mul_dvd_mul_iff_left u).mp (by rw [mul_one];exact h)))
  have ny : b ∉ P ⊓ Q := by
    rw [t,Ideal.mem_span_singleton,mul_comm]
    exact fun h => (show a ∈ maximalIdeal _ by rw [m];exact Ideal.subset_span (by simp))
      (isUnit_of_dvd_one ((mul_dvd_mul_iff_left w).mp (by rw [mul_one];exact h)))
  rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› g.1 with ha|hb
  · have h := (Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› g.2).resolve_left (fun z => nx ⟨ha,z⟩)
    obtain ⟨i,j⟩ := two_factors w u (P:=P) (Q:=Q) (by rw [mul_comm b];exact t) ha h
    exact ⟨b,a,mul_comm _ _,i,j,by rw [Set.pair_comm]; exact m⟩
  have h := (Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› g.2).resolve_right (fun z => ny ⟨hb,z⟩)
  obtain ⟨i,j⟩ := two_factors u w t hb h
  exact ⟨a,b,rfl,i,j,m⟩
end

section
/-! I, §7.1. The two cycles of the original model with their ordered, reduced attachments. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace

/-- Incidence data of the ordinary special fibre on the regular surface.
The equality of stalk ideals includes the multiplicity of each component. -/
structure Configuration (E : Scheme.{u}) (π : X ⟶ Spec (.of (PowerSeries K))) where
  line : Vertex → (E ⟶ X)
  closed : ∀ v, IsClosedImmersion (line v)
  cut : Label → X
  injective : Function.Injective cut
  points : ∀ α, IsClosed ({cut α} : Set X)
  meet : ∀ {α v w}, joins α v w →
    cut α ∈ Set.range (line v) ∧ cut α ∈ Set.range (line w)
  only : ∀ {v w}, v ≠ w → ∀ x, x ∈ Set.range (line v) → x ∈ Set.range (line w) →
    ∃ α, joins α v w ∧ x = cut α
  central : ∀ x, Ideal.span {atBase π x PowerSeries.X} =
    ⨅ v, (line v).ker.stalkIdeal x
  ordinary : ∀ α, ∃ a b : X.presheaf.stalk (cut α),
    atBase π (cut α) PowerSeries.X = a*b ∧ maximalIdeal _ = Ideal.span {a,b}

theorem branch_ideal {j : E ⟶ X} [IsClosedImmersion j] {p : E} {x : X} (s : j p = x) :
    RingHom.ker (fromPoint j p s) = j.ker.stalkIdeal x := by
  subst x
  rw [at_self]
  exact j.ker_stalkMap_of_isClosedImmersion _

theorem at_node {α : Label} {v w m : Vertex} (e : joins α v w)
    (u : joins α v m) : w = m := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [joins] at u <;> exact u.symm
end

end
end EPI.FastChain.Thickness
