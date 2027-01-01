import EPIPaperICommonNestedGeometricSections094

/-! I 2.6. Simultaneous conormal realization gives the parameter conclusion for finite free section complexes. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
open IsLocalRing EPI.ActualNormalConnecting.Realized
open scoped TensorProduct
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module

section
/-! Paper I, Proposition 2.6. From simultaneous realization to disjoint blocks of the indicated sizes. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
variable [X.Over (Spec (.of (ResidueField R)))]
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  {J : Type*} [Fintype J]
  {r : X ⟶ Y} {M : J → X.Modules} (d : Module.Dual (ResidueField R) (CotangentSpace R) → Direction r)
  [∀ v, IsClosedImmersion (d v).j] [∀ v, (d v).Y.Over (Spec (.of (ResidueField R)))]
  [∀ v, (d v).j.IsOver (Spec (.of (ResidueField R)))]
  (P : ∀ a, LiftedLine d (M a)) (C : ∀ a, Realized (ResidueField R) (M a))
  (t : ∀ v, Parameter (d v).j) (ht : ∀ v, Induced (d v).j (d v).ε (t v))
  (b₀ : ∀ a, Module.finrank (ResidueField R) (Cohomology (unitLine (C a).ideal.subscheme) 0) = 1)
  [IsClosedImmersion r] {G : Type*} {z : G → Γ(Y,⊤)} (f : G → Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[(ResidueField R)] (ResidueField R))
  (gen : r.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z)))
  (ev : ∀ v, (d v).Evaluates z f v)
  {U W : J → Type*}
  [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)]
  [∀ a, Module.Finite R (U a)] [∀ a, Module.Finite R (W a)]
  [∀ a, Module.Free R (U a)] [∀ a, Module.Free R (W a)]
  (F : (a : J) → U a →ₗ[R] W a)
  (s : (ResidueField R) →+* R) (hs : Function.RightInverse s (residue R))

include ht b₀ gen ev

/-- Parameter blocks of 2.6 for the simultaneous realization property and arbitrary finite free section presentations.
The comparison at the closed point is only numerical. At a dual point
one only needs the representation of epsilon on sections. -/
theorem simultaneous_blocks
    (h : ∀ T : ∀ a, (C a).rows, ∃ v, ∀ a,
      ∃! e, (curve (ResidueField R) (d v).j (t v) (C a).ideal).Fixed (T a) e)
    (h₀ : ∀ a, Module.finrank (ResidueField R) (LinearMap.ker (special (F a))) = 1)
    (h₁ : ∀ a, Module.finrank (ResidueField R) (HOne F a) = Module.finrank (ResidueField R) (C a).group)
    (read : ∀ v a, Computes (F a) (tangentMap s hs v) ((P a).N v) (d v).ε) :
    SectionBlocks F (fun a => Module.finrank (ResidueField R) (C a).group) := by
  exact geometric_blocks (ResidueField R) d P C F s hs
    (G := fun a => (C a).group)
    (linear_lifting_test (ResidueField R) d P C t ht b₀ f gen ev h) h₀ h₁ read
end

end
end EPI.Incidence.NormalDirections.Nested
