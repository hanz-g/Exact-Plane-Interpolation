import EPIPaperICommonThicknessPullbackJets

/-! I, §7.1. Pull the two arcs through the original model to recover the exact thickness and vertical orders. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Preserve the linear term through the original uncontracted arc. -/
variable {Z : Scheme.{u}} {z : Z} {x : X} {i : Z ⟶ Y} {c : X ⟶ Y}
    {f : Spec (.of (PowerSeries K)) ⟶ Z}

/-- The specified branch factors through x on the original regular model. -/
def Through (c : X ⟶ Y) (x : X) (f : Spec (.of (PowerSeries K)) ⟶ Z)
    (i : Z ⟶ Y) : Prop :=
  ∃ a : Spec (.of (PowerSeries K)) ⟶ X, a (closedPoint (PowerSeries K)) = x ∧
    a ≫ c = f ≫ i

theorem Through.linear (u : Through c x f i) (v : f (closedPoint (PowerSeries K)) = z)
    (w : c x = i z) {b : Y.presheaf.stalk (i z)}
    (h : Completion.pull f v (i.stalkMap z b) ∉ maximalIdeal _ ^ 2) :
    fromPoint c x w b ∉ maximalIdeal _ ^ 2 := by
  obtain ⟨a,l,e⟩ := u
  have := arc_local l
  rw [← arc_compare l w v e] at h
  exact fun m => h (local_power _ m)
end

section
/-! I, §7.1. Compute both the thickness and all the vertical orders for the lifted coordinates. -/
open Specialization Plumbing EPI.Incidence.Coble.TwistedNode
variable {Z : Scheme.{u}} {z : Z} {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))}
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt z f g}
    [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
    {c : X ⟶ Y} {n : ℕ}

/-- Read the thickness of the completed node from the actual ordinary
crossings, without choosing a prior order for the smoothing parameter. -/
theorem on_walk (l : Lift i π t)
    (d : Walk K E c (atBase π (i z) PowerSeries.X) n)
    (h : Through c (d.joint 0 (Nat.zero_le n)).x f i)
    (k : Through c (d.joint n le_rfl).x g i) :
    (∃ w, IsUnit w ∧ l.c = PowerSeries.X^(n+1) * w) ∧
    ∃ a b : Y.presheaf.stalk (i z),
      l.u - algebraMap _ (formalRing _) a ∈ maximalIdeal _ ^ (n+2) ∧
      l.v - algebraMap _ (formalRing _) b ∈ maximalIdeal _ ^ (n+2) ∧ d.Profile a b := by
  obtain ⟨a,b,ha,hb,m,u,v,w⟩ := approximate_lift l n
  obtain ⟨e,o⟩ := d.profile rfl u (h.linear t.left _ v) (k.linear t.right _ w) m
  exact ⟨e,a,b,ha,hb,o⟩
end

end
end EPI.FastChain.Thickness
