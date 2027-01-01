import EPIPaperICommonNestedEpsilonRestriction094
import EPIPaperICommonNestedSectionBlocks094

/-! I 2.6. Reading the first-order representation on actual sections suffices. -/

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
/-! Paper I, Proposition 2.6. Only the epsilon action is needed to identify section complexes. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module R U] [Module R W]
  (F : U →ₗ[R] W) (φ : R →+* DualNumber (ResidueField R))

/-- A section complex over the dual numbers need only give an
additive identification respecting epsilon. No chosen comparison of
connecting maps, bases or restriction maps is part of this datum. -/
def Computes (N : InvertibleSheaf Y) (ε : Γ(Y,⊤)) : Prop :=
  letI _ := φ.toAlgebra
  ∃ e : LinearMap.ker (F.baseChange (DualNumber (ResidueField R))) ≃+ Γ(N.obj,⊤),
    ∀ x, e ((TrivSqZeroExt.inr (1 : ResidueField R) : DualNumber (ResidueField R)) • x) =
      ε • e x

theorem Computes.detect {N : InvertibleSheaf Y} {ε : Γ(Y,⊤)}
    (h : Computes F φ N ε) (x : visible F φ) :
    ∃ y : Γ(N.obj,⊤), ε • y ≠ 0 := by
  let _ := φ.toAlgebra
  obtain ⟨e,he⟩ := h
  obtain ⟨z,hz⟩ := x
  refine ⟨e z,fun b => hz (e.injective ?_)⟩
  rw [he,b,_root_.map_zero]
end

section
/-! Paper I, Proposition 2.6. Lifting the marked equation. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module R U] [Module R W]
  (F : U →ₗ[R] W) (φ : R →+* DualNumber (ResidueField R))
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {V : Type*} {r : X ⟶ Y} {M : X.Modules} (d : V → Direction r) (v : V)
  [(d v).Y.Over (Spec (.of K))] [(d v).j.IsOver (Spec (.of K))]
  (P : LiftedLine d M) (C : Realized K M)

/-- An actual section comparison yields a lift of the chosen equation,
with the specific identification of the central line bundle. -/
theorem visible_lifts
    (read : Computes F φ (P.N v) (d v).ε) (x : visible F φ) :
    extendsIn d P C v := by
  obtain ⟨y,hy⟩ := Computes.detect F φ read x
  exact restriction_onto (d v).j (d v).T (d v).hp (P.N v) K
    (P.onSlice v) C.rank y hy _
end

section
/-! Paper I, Proposition 2.6. Surjectivity gives all disjoint parameter blocks. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {J : Type*} [Fintype J]
  {r : X ⟶ Y} {M : J → X.Modules} (d : Module.Dual (ResidueField R) (CotangentSpace R) → Direction r)
  [∀ v, (d v).Y.Over (Spec (.of K))]
  [∀ v, (d v).j.IsOver (Spec (.of K))]
  (P : ∀ a, LiftedLine d (M a)) (C : ∀ a, Realized K (M a))
  {U W G : J → Type*}
  [∀ a, AddCommGroup (G a)] [∀ a, Module (ResidueField R) (G a)]
  [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)]
  [∀ a, Module.Finite R (U a)] [∀ a, Module.Finite R (W a)]
  [∀ a, Module.Free R (U a)] [∀ a, Module.Free R (W a)]
  (F : (a : J) → U a →ₗ[R] W a)
  (s : (ResidueField R) →+* R) (hs : Function.RightInverse s (residue R))

/-- The local conclusion of 2.6 for any finite free presentations.
The comparison at the closed point is only numerical. At a dual point
one only needs the representation of epsilon on sections. -/
theorem geometric_blocks
    (test : ∃ L : Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R]
        ((a : J) → (G a)), Function.Surjective L ∧
      ∀ v a, L v a = 0 ↔ extendsIn d (P a) (C a) v)
    (h₀ : ∀ a, Module.finrank (ResidueField R) (LinearMap.ker (special (F a))) = 1)
    (h₁ : ∀ a, Module.finrank (ResidueField R) (HOne F a) = Module.finrank (ResidueField R) (G a))
    (read : ∀ v a, Computes (F a) (tangentMap s hs v) ((P a).N v) (d v).ε) :
    SectionBlocks F (fun a => Module.finrank (ResidueField R) (G a)) := by
  obtain ⟨L,onto,zero⟩ := test
  exact blocks_of_finite_tangent F s hs L onto h₀ h₁
    (fun v x a => (zero v a).mpr (visible_lifts (F a) (tangentMap s hs v)
      K d v (P a) (C a) (read v a) (x a)))
end

end
end EPI.Incidence.NormalDirections.Nested
