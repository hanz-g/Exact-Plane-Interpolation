import EPIPaperICommonNestedLocalDirections094
import EPIPaperICommonNestedJointParameters094

/-! I 2.6. Section tests of the pointed local family. -/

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
/-! Paper I, Proposition 2.6. Actual local family and all tests on the closed fibre. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  {J : Type*} [Fintype J] {M : J → X.Modules}
  (C : ∀ a, Realized (ResidueField R) (M a))
  (N : J → InvertibleSheaf Y) (u : ∀ a, M a ≅ (pullback r).obj (N a).obj)
  {U W : J → Type*}
  [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)]
  [∀ a, Module.Finite R (U a)] [∀ a, Module.Finite R (W a)]
  [∀ a, Module.Free R (U a)] [∀ a, Module.Free R (W a)]
  (F : (a : J) → U a →ₗ[R] W a)

include u

/-- Local consequence of (2.2) for any actual flat family and
finite free section presentations. All directions, fibre equations,
and line bundles on infinitesimal fibres come from this one family. -/
theorem local_blocks
    (b₀ : ∀ a, Module.finrank (ResidueField R)
      (Cohomology (unitLine (C a).ideal.subscheme) 0) = 1)
    (h : Realizes (ResidueField R) (closedPoint R) p b (fun a => (C a).ideal))
    (h₀ : ∀ a, Module.finrank (ResidueField R) (LinearMap.ker (special (F a))) = 1)
    (h₁ : ∀ a, Module.finrank (ResidueField R) (HOne F a) =
      Module.finrank (ResidueField R) (C a).group)
    (read : ∀ v a, Computes (F a) (tangentMap s hs v)
      ((InvertibleSheaf.pullback (localDirection s hs base p b v).f).obj (N a))
      (localDirection s hs base p b v).ε) :
    SectionBlocks F (fun a => Module.finrank (ResidueField R) (C a).group) := by
  have closed := fibre_closed_point p b
  exact simultaneous_blocks (localDirection s hs base p b)
    (fun a => baseChangedLine _ (N a) (u a)) C
    (localParameter s hs base p b) (local_induced s hs base p b) b₀
    cotangentValue (fibre_equations p b) (equations_evaluate s hs base p b)
    F s hs ((local_realizes s hs base p b _).mp h) h₀ h₁ read
end

end
end EPI.Incidence.NormalDirections.Nested
