import EPIPaperICommonNestedJointParameters094
import EPIPaperICommonNormalDirectionsAmbient093
import EPIPaperICommonNestedLocalBlocks094

/-! I 2.6. Disjoint parameters of intrinsic lengths from (2.2) and section presentations. -/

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
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.SectionCurve

section
/-! Paper I, Proposition 2.6. The dimensions on the original curves are intrinsic. -/
attribute [local instance 3000] groupModule
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  (I : X.IdealSheafData)

/-- Intrinsic block length. -/
def normalLength : ℕ :=
  Module.finrank K (Cohomology (normal I) 1)

def constantDimension : ℕ :=
  Module.finrank K (Cohomology (unitLine I.subscheme) 0)

theorem constantDimension_one [X.IsProjectiveOver K]
    [GeometricallyIntegral (I.subscheme ↘ Spec (.of K))] :
    constantDimension K I = 1 := by
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  let e : unitLine I.subscheme ≅ (InvertibleSheaf.trivial I.subscheme).obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm
  refine (cohomologyBaseLinearEquivOfIso K e 0).finrank_eq.trans ?_
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K (X := I.subscheme)

theorem central_dimensions {M : X.Modules} (C : Realized K M) :
    Module.finrank K (Cohomology M 0) = 1 ∧
    Module.finrank K (Cohomology M 1) = normalLength K C.ideal := by
  refine ⟨?_,C.read.finrank_eq⟩
  rw [finrank_cohomology_zero_eq_finrank_globalSections]
  exact C.rank

theorem normalLength_formula [X.IsProjectiveOver K] [IsIntegral I.subscheme]
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
    [GeometricallyIntegral (I.subscheme ↘ Spec (.of K))]
    (h : I.IsEffectiveCartier)
    (z : classIntersectionNumber K X (divisor h) (divisor h) < 0) :
    (normalLength K I : ℤ) =
      (Module.finrank K (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) : ℤ) -
        1 - classIntersectionNumber K X (divisor h) (divisor h) :=
  normal_dimension h z
end

section
/-! Paper I, Proposition 2.6. From (2.2) to blocks of intrinsic lengths. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [LocallyOfFinitePresentation p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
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

/-- Once the joint Kodaira–Spencer map is onto, it suffices to
compute sections on the first-order fibres and the two central dimensions. -/
theorem blocks_2_2 (I : J → X.IdealSheafData) (e : ∀ a, (C a).ideal = I a)
    (one : ∀ a, constantDimension (ResidueField R) (I a) = 1)
    (onto : Function.Surjective (normalArrow (ResidueField R) I ∘
      kodairaSpencer (ResidueField R) (closedPoint R) p b))
    (h₀ : ∀ a, Module.finrank (ResidueField R) (LinearMap.ker (special (F a))) =
      Module.finrank (ResidueField R) (Cohomology (M a) 0))
    (h₁ : ∀ a, Module.finrank (ResidueField R) (HOne F a) =
      Module.finrank (ResidueField R) (Cohomology (M a) 1))
    (read : ∀ v a, Computes (F a) (tangentMap s hs v)
      ((InvertibleSheaf.pullback (localDirection s hs base p b v).f).obj (N a))
      (localDirection s hs base p b v).ε) :
    SectionBlocks F (fun a => normalLength (ResidueField R) (I a)) := by
  have rflI : (fun a => (C a).ideal) = I := funext e
  subst I
  have h := (family_2_2 (ResidueField R) (closedPoint R) p b
    (fun a => (C a).ideal) (fun a => (C a).cartier) (fun a => (C a).rigid)).mpr onto
  exact local_blocks s hs base p b C N u F one h
    (fun a => (h₀ a).trans (central_dimensions _ (C a)).1)
    (fun a => (h₁ a).trans (central_dimensions _ (C a)).2) read
end

section
/-! Paper I, Proposition 2.6. Geometric parameter lengths for arbitrary negative curves. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [LocallyOfFinitePresentation p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  {J : Type*} [Fintype J] [X.IsProjectiveOver (ResidueField R)]
  [GeometricallyIntegral (X ↘ Spec (.of (ResidueField R)))]
  (I : J → X.IdealSheafData)
  [∀ a, IsIntegral (I a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  [∀ a, GeometricallyIntegral ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  (d : ∀ a, (I a).IsEffectiveCartier)
  (N : J → InvertibleSheaf Y) (u : ∀ a, (divLine (d a)).obj ≅ (pullback r).obj (N a).obj)
  {U W : J → Type*}
  [∀ a, AddCommGroup (U a)] [∀ a, AddCommGroup (W a)]
  [∀ a, Module R (U a)] [∀ a, Module R (W a)]
  [∀ a, Module.Finite R (U a)] [∀ a, Module.Finite R (W a)]
  [∀ a, Module.Free R (U a)] [∀ a, Module.Free R (W a)]
  (F : (a : J) → U a →ₗ[R] W a)

include u

/-- Proposition 2.6, second assertion, for negative curves with
local finite free section presentations. This does not require SNC. -/
theorem negative_blocks (acyclic : Acyclic X) (dimension : topologicalKrullDim X ≤ 2)
    (z : ∀ a, classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) < 0)
    (onto : Function.Surjective (normalArrow (ResidueField R) I ∘
      kodairaSpencer (ResidueField R) (closedPoint R) p b))
    (h₀ : ∀ a, Module.finrank (ResidueField R) (LinearMap.ker (special (F a))) =
      Module.finrank (ResidueField R) (Cohomology (divLine (d a)).obj 0))
    (h₁ : ∀ a, Module.finrank (ResidueField R) (HOne F a) =
      Module.finrank (ResidueField R) (Cohomology (divLine (d a)).obj 1))
    (read : ∀ v a, Computes (F a) (tangentMap s hs v)
      ((InvertibleSheaf.pullback (localDirection s hs base p b v).f).obj (N a))
      (localDirection s hs base p b v).ε) :
    SectionBlocks F (fun a => normalLength (ResidueField R) (I a)) ∧
    ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) := by
  choose C e using fun i => realize_curve acyclic dimension (d i) (z i)
  exact ⟨blocks_2_2 s hs base p b C N u F I e
    (fun a => constantDimension_one (ResidueField R) (I a)) onto h₀ h₁ read,
    fun a => normalLength_formula (ResidueField R) (I a) (d a) (z a)⟩
end

end
end EPI.Incidence.NormalDirections.Nested
