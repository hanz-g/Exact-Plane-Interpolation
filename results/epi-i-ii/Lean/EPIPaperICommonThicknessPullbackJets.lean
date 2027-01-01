import EPIPaperICommonPlumbingTotalNodes
import EPIPaperICommonThicknessThicknessAndOrders

/-! I, §7.1. Approximate the completed coordinates on the same local ring and retain the prescribed initial jets. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. The two routes from a normalization arc into the contraction induce the same pullback. -/
open Plumbing
variable {x : X} {y : Y} {c : X ⟶ Y}
    {f : Spec (.of (PowerSeries K)) ⟶ X}

theorem arc_local (v : f (closedPoint (PowerSeries K)) = x) :
    IsLocalHom (Completion.pull f v) := by
  subst x
  exact Scheme.isLocalHom_stalkClosedPointTo' _

theorem arc_comp (v : f (closedPoint (PowerSeries K)) = x) (e : c x = y)
    (a : Y.presheaf.stalk y) :
    Completion.pull f v (fromPoint c x e a) =
      Completion.pull (f ≫ c) ((congrArg c v).trans e) a := by
  subst x y
  rw [at_self]
  exact (congrArg (fun q => CommRingCat.Hom.hom q a) (Scheme.stalkClosedPointTo_comp f c)).symm

theorem arc_compare {Z : Scheme.{u}} {z : Z} {g : Spec (.of (PowerSeries K)) ⟶ Z}
    {i : Z ⟶ Y} (v : f (closedPoint (PowerSeries K)) = x) (e : c x = i z)
    (u : g (closedPoint (PowerSeries K)) = z) (w : f ≫ c = g ≫ i) (a : Y.presheaf.stalk (i z)) :
    Completion.pull f v (fromPoint c x e a) = Completion.pull g u (i.stalkMap z a) := by
  rw [arc_comp,← show fromPoint i z rfl a = i.stalkMap z a by rw [at_self],
    arc_comp]
  have t (h l : Spec (.of (PowerSeries K)) ⟶ Y) (m : h = l)
      (p : h (closedPoint (PowerSeries K)) = i z)
      (q : l (closedPoint (PowerSeries K)) = i z) :
      Completion.pull h p a = Completion.pull l q a := by subst l; rfl
  exact t _ _ w _ _
end

section
/-! I, §7.1. A power-series coordinate has a nonzero linear term after any sufficiently close approximation. -/
open Plumbing Specialization
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

theorem local_power (f : A →+* B) [IsLocalHom f] {a : A} {n : ℕ}
    (h : a ∈ maximalIdeal _ ^ n) : f a ∈ maximalIdeal _ ^ n := by
  have l : (maximalIdeal A).map f ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.mpr fun u hu => fun v => hu (isUnit_of_map_unit f u v)
  apply Ideal.pow_right_mono l
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem coordinate_jet [IsNoetherianRing A]
    (l : formalRing A →+* PowerSeries K) (hl : Function.Surjective l)
    {u : formalRing A} (e : l u = PowerSeries.X) {g : A}
    {n : ℕ} (h : u - algebraMap A (formalRing A) g ∈ maximalIdeal _ ^ (n+2)) :
    g ∈ maximalIdeal A ∧
    l (algebraMap A (formalRing A) g) ∉ maximalIdeal _ ^ 2 := by
  let b := l (algebraMap A (formalRing A) g)
  have v : PowerSeries.X - b ∈ maximalIdeal _ ^ 2 := by
    rw [← map_maximalIdeal_of_surjective _ hl,← Ideal.map_pow]
    have h' : u - algebraMap A (formalRing A) g ∈ maximalIdeal _ ^ 2 :=
      Ideal.pow_le_pow_right (by omega) h
    have z := Ideal.mem_map_of_mem l h'
    rw [map_sub,e] at z
    exact z
  have hx : (PowerSeries.X : PowerSeries K) ∈ maximalIdeal _ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  constructor
  · intro z
    have m : b ∈ maximalIdeal _ := by
      simpa only [sub_sub_cancel] using sub_mem hx (Ideal.pow_le_self (by decide : 2 ≠ 0) v)
    exact m ((z.map _).map l)
  intro t
  have y := add_mem v (show b ∈ maximalIdeal _ ^ 2 from t)
  rw [sub_add_cancel,PowerSeries.maximalIdeal_eq_span_X,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff] at y
  simpa using y 1 (by decide)
end

section
/-! I, §7.1. Pass from formal coordinates to a product congruence on the actual local ring. -/
open Plumbing Specialization EPI.Incidence.Coble.TwistedNode
variable {A : Type u} [CommRing A] [IsLocalRing A]

theorem product_jet [IsNoetherianRing A] {u v : formalRing A} {g h a : A} {n : ℕ}
    (e : u*v = algebraMap A (formalRing A) a)
    (l : u - algebraMap A (formalRing A) g ∈ maximalIdeal _ ^ n)
    (r : v - algebraMap A (formalRing A) h ∈ maximalIdeal _ ^ n) :
    g*h - a ∈ maximalIdeal A ^ n := by
  rw [in_power,map_sub,sub_eq_zero] at l r
  have t := congrArg (AdicCompletion.evalₐ (maximalIdeal A) n) e
  rw [map_mul,l,r] at t
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,sub_eq_zero]
  exact t

theorem branch_onto (i : Fin 2) : Function.Surjective (nodeBranch K i) := by
  intro p
  obtain ⟨a,v,w⟩ := simultaneous_lift p p rfl
  fin_cases i
  · exact ⟨a,v⟩
  exact ⟨a,w⟩

omit [IsLocalRing A] in
theorem lifted_jet {l : A →+* SpecialChart K}
    {u : A} (hl : Function.Surjective l) (i : Fin 2)
    (h : l u = axis K i) :
    Function.Surjective ((nodeBranch K i).toRingHom.comp l) ∧
      ((nodeBranch K i).toRingHom.comp l) u = PowerSeries.X :=
  ⟨(branch_onto _).comp hl,(congrArg (nodeBranch K i) h).trans (same_axis _)⟩
end

section
/-! I, §7.1. Approximate the two prescribed axes at the same order and retain their nonzero first jets. -/
open Specialization Plumbing EPI.Incidence.Coble.TwistedNode
variable {Z : Scheme.{u}} {z : Z} {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))}
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt z f g}
    [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

theorem approximate_lift (l : Lift i π t) (n : ℕ) :
    ∃ a b : Y.presheaf.stalk (i z),
      l.u - algebraMap _ (formalRing _) a ∈ maximalIdeal _ ^ (n+2) ∧
      l.v - algebraMap _ (formalRing _) b ∈ maximalIdeal _ ^ (n+2) ∧
      a*b - atBase π (i z) l.c ∈ maximalIdeal _ ^ (n+2) ∧ b ∈ maximalIdeal _ ∧
      Completion.pull f t.left (i.stalkMap z a) ∉ maximalIdeal _ ^ 2 ∧
      Completion.pull g t.right (i.stalkMap z b) ∉ maximalIdeal _ ^ 2 := by
  obtain ⟨a,ha⟩ := near (n+2) l.u
  obtain ⟨b,hb⟩ := near (n+2) l.v
  have s : Function.Surjective (specializeAt i t) :=
    t.equiv.surjective.comp (closed_surjective (l:=(i.stalkMap z).hom) (i.stalkMap_surjective z))
  obtain ⟨u,hu⟩ := lifted_jet s 0 l.left
  obtain ⟨v,hv⟩ := lifted_jet s 1 l.right
  have A := coordinate_jet _ u hu ha
  have B := coordinate_jet _ v hv hb
  refine ⟨a,b,ha,hb,product_jet l.product ha hb,B.1,?_,?_⟩
  · rw [← (t.jets.reads _).1]
    exact A.2
  rw [← (t.jets.reads _).2]
  exact B.2
end

end
end EPI.FastChain.Thickness
