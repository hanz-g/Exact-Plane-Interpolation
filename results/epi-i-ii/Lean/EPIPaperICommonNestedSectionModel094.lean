import EPIPaperICommonNestedProperCohomology094
import EPIPaperICommonNestedLocalBlocks094

/-! I 2.6. The first differential of the minimal complex is a section test on all fibres. -/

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
/-! Paper I, Proposition 2.6. Specialization at a dual point respects epsilon on sections. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Y.Over (Spec (.of R))] (N : InvertibleSheaf Y)
  {Q : CochainComplex (ModuleCat.{u} R) ℤ} [Q.IsStrictlyGE 0]
  (h : Represents N.obj Q)

include h

/-- The identification of section modules of the minimal complex over
a dual point respects multiplication by the actual global parameter. -/
theorem Represents.dual
    (φ : R →+* DualNumber (ResidueField R)) (f : X ⟶ Y)
    (g : X ⟶ Spec (.of (DualNumber (ResidueField R))))
    (sq : IsPullback f g (Y ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ))) :
    Computes (firstTest Q) φ ((InvertibleSheaf.pullback f).obj N)
      (parameterOn (ResidueField R) g) := by
  let _ := φ.toAlgebra
  let _ : X.Over (Spec (.of (DualNumber (ResidueField R)))) := ⟨g⟩
  let e := h.sections (DualNumber (ResidueField R)) f sq
  refine ⟨e.toAddEquiv,fun x => ?_⟩
  exact e.map_smul DualNumber.eps x
end

section
/-! Paper I, Proposition 2.6. A section model supplied by properness and flatness. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  (p : Y ⟶ Spec (.of R)) (N : InvertibleSheaf Y)

/-- A section presentation carries the full base-change statement:
its first matrix computes the sections of this very line on every
fibre product, not merely the dimensions on geometric fibres. -/
structure SectionModel where
  Q : CochainComplex (ModuleCat.{u} R) ℤ
  positive : Q.IsStrictlyGE 0
  minimal : Q.IsMinimal
  free : ∀ i, Module.Free R (Q.X i)
  finite : ∀ i, Module.Finite R (Q.X i)
  computes : let _ : Y.Over (Spec (.of R)) := ⟨p⟩; Represents N.obj Q

theorem exists_model [IsProper p] [Flat p] : Nonempty (SectionModel p N) := by
  let _ : Y.Over (Spec (.of R)) := ⟨p⟩
  have : IsProper (Y ↘ Spec (.of R)) := inferInstanceAs (IsProper p)
  have : Flat (Y ↘ Spec (.of R)) := inferInstanceAs (Flat p)
  obtain ⟨Q,u,m,f,h⟩ := proper_model (R := R) N
  exact ⟨⟨Q,u,m,fun i => (f i).1,fun i => (f i).2,h⟩⟩

variable {p N} (A : SectionModel p N)

abbrev SectionModel.test := firstTest A.Q

def SectionModel.sections (S : Type u) [CommRing S] [Algebra R S]
    [X.Over (Spec (.of S))] (g : X ⟶ Y)
    (sq : IsPullback g (X ↘ Spec (.of S)) p
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    LinearMap.ker (A.test.baseChange S) ≃ₗ[S] Γ((Scheme.Modules.pullback g).obj N.obj,⊤) := by
  let _ : Y.Over (Spec (.of R)) := ⟨p⟩
  have := A.positive
  exact Represents.sections A.computes S g sq
end

section
/-! Paper I, Proposition 2.6. Both central dimensions of the section matrix. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {p : Y ⟶ Spec (.of R)} {N : InvertibleSheaf Y} (A : SectionModel p N)
  [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {M : X.Modules} (u : M ≅ (pullback r).obj N.obj)

include b u

theorem SectionModel.central :
    Module.finrank (ResidueField R) (LinearMap.ker (special A.test)) =
      Module.finrank (ResidueField R) (Cohomology M 0) ∧
    Module.finrank (ResidueField R)
        ((ResidueField R ⊗[R] A.Q.X 1) ⧸ LinearMap.range (special A.test)) =
      Module.finrank (ResidueField R) (Cohomology M 1) := by
  let _ : Y.Over (Spec (.of R)) := ⟨p⟩
  have := A.positive
  have q : Represents N.obj A.Q := A.computes
  refine ⟨?_,?_⟩
  · exact ((zeroComplexKernel A.Q (ResidueField R)).symm ≪≫ₗ
      (q (ResidueField R) X r b 0).some ≪≫ₗ
      (cohomologyBaseLinearEquivOfIso (ResidueField R) u 0).symm).finrank_eq
  · exact (q.obstruction A.minimal r b ≪≫ₗ
      (cohomologyBaseLinearEquivOfIso (ResidueField R) u 1).symm).finrank_eq
end

section
/-! Paper I, Proposition 2.6. Evaluation of the actual model at an arbitrary local tangent vector. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {N : InvertibleSheaf Y} (A : SectionModel p N)

theorem SectionModel.at_direction (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    Computes A.test (tangentMap s hs v)
      ((InvertibleSheaf.pullback (localDirection s hs base p b v).f).obj N)
      (localDirection s hs base p b v).ε := by
  let _ : Y.Over (Spec (.of R)) := ⟨p⟩
  have := A.positive
  let a := affinePoint s hs base v
  exact Represents.dual N A.computes (tangentMap s hs v)
    (Limits.pullback.fst p a.val) (projection (ResidueField R) p a)
    (IsPullback.of_hasPullback p a.val)
end

end
end EPI.Incidence.NormalDirections.Nested
