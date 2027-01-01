import SmoothSlice

/-! # The two general assertions for ordered families

The marks come from the two compatible ordered towers. Each individual
section admits its own affine chart over a local base. Thus no shared
coordinates, distinguished frame, or independence of velocities is
needed to apply the first two assertions of Proposition 2.6.
-/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}}
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow
open EPI.ExtRow.Thickening EPI.Incidence.Coble.NormalPencil
open IsLocalRing EPI.ActualNormalConnecting.Realized
open LineExtension
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module
open Module
open scoped Matrix
open Scheme.IdealSheafData Opposite
open EPI.NativeProductBlowupTower
open RingTheory.Sequence

section
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  {n : ℕ} (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  {S : Scheme.{u}} (W : BlowupTower S n Y)
  (G : S ⟶ Proj (homogeneousSubmodule K V))
  {s : Proj (homogeneousSubmodule K V) ⟶ S}
  (k : s ≫ G = 𝟙 _)
  {D : Fin n → S.IdealSheafData}
  (order : InOrder D W)
  (closed : InOrder (fun i => (D i).comap s) T)
  {r : X ⟶ Y} (square : r ≫ W.toBase = T.toBase ≫ s)

include k square order closed in
/-- Markings of ordered blow-ups come from the actual total transforms.
The conclusion needs only the commuting square, not its cartesianness,
or any first-order freedom of the centres. -/
theorem ordered_marks : TowerMarks K r T := by
  let L := LineBundleClass.pullback G (line K V)
  constructor
  · refine ⟨LineBundleClass.pullback W.toBase L,?_⟩
    rw [LineBundleClass.pullback_comp,square]
    unfold L
    rw [LineBundleClass.pullback_comp,Category.assoc,k,Category.comp_id,total_line]
  · intro i
    obtain ⟨d,_⟩ := ordered_exceptional L order i
    obtain ⟨c,hc⟩ := ordered_exceptional (line K V) closed i
    refine ⟨mk d.toInvertibleSheaf,?_⟩
    have e : ((D i).comap W.toBase).comap r = ((D i).comap s).comap T.toBase := by
      rw [← comap_comp,square,comap_comp]
    rw [restrict_ideal_mark _ d r _ c e,hc,total_inverse,inv_inv]
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Algebra (ResidueField R) R]
  [X.Over (Spec (.of (ResidueField R)))] [IsAlgClosed (ResidueField R)]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (pb : IsPullback G (Z ↘ Spec (.of R))
    (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
  (split : closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _)
  (z : Fin n → (Spec (.of R) ⟶ Z)) [∀ i, IsClosedImmersion (z i)]
  (hz : ∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _)
  (o : Spec (.of (ResidueField R)))
  (dist : Function.Injective (fun i => z i (closedPoint R o)))
  (W : BlowupTower Z n Y) (rel : InOrder (fun i => (z i).ker) W)
  (ord : InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) split)) T)

include hV hz dist rel ord in
/-- An arbitrary ordered configuration of disjoint sections over a
local base, even a constant configuration. No assumption on its motion,
the existence of a frame, or a common affine chart is made. -/
theorem arbitrary_ordered_family :
    IsRegularPointTower _ T ∧
    Smooth (W.toBase ≫ Z ↘ Spec (.of R)) ∧
    IsProper (W.toBase ≫ Z ↘ Spec (.of R)) ∧
    ∃ r : X ⟶ Y,
      IsPullback r T.toBase W.toBase (centralMap pb (closedPoint R) split) ∧
      IsPullback r (X ↘ Spec (.of (ResidueField R)))
        (W.toBase ≫ Z ↘ Spec (.of R)) (closedPoint R) ∧
      TowerMarks (ResidueField R) r T := by
  let J := ∏ i, (z i).ker
  let s := centralMap pb (closedPoint R) split
  have b₀ := centralMap_square pb (closedPoint R) split
  choose c hc hsc hker using fun i => graph_specializes b₀ (z i) (hz i) o
  have inj : Function.Injective c := by
    intro i j w
    exact dist ((hsc i).symm.trans ((congrArg s w).trans (hsc j)))
  have := Module.finite_of_finrank_eq_succ hV
  have sm : SmoothOfRelativeDimension 2
      (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R))) := by
    change SmoothOfRelativeDimension 2 (projToSpec (ResidueField R) V)
    simpa using smoothOfRelativeDimension_projToSpec (ResidueField R)
      (Module.finBasisOfFinrankEq (ResidueField R) V hV)
  have tower := (ordered_points (ResidueField R) ord c inj hc hker).1
  obtain ⟨e,he⟩ := ordered_product rel
  obtain ⟨smooth,proper⟩ := graph_smooth_proper hV G pb z hz o dist (J:=J) rfl
  have h : Smooth (W.toBase ≫ Z ↘ Spec (.of R)) ∧ IsProper (W.toBase ≫ Z ↘ Spec (.of R)) := by
    rw [← he,Category.assoc]
    exact ⟨inferInstance,inferInstance⟩
  obtain ⟨r,sq⟩ := ordered_base_change (fun i => (z i).ker) (J:=J) rfl b₀
    (relative_graph_exceptional hV G pb z hz o dist rfl) T ord
  have t : IsPullback (r ≫ e.inv) T.toBase W.toBase s := by
    refine sq.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp [← he,J]
    · simp [s]
  have b := t.paste_vert b₀
  rw [comp_over] at b
  have l := centralMap_left pb (closedPoint R) split
  exact ⟨tower,h.1,h.2,_,t,b,ordered_marks T W G l rel ord t.w⟩
end

section
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Algebra (ResidueField R) R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))] [IsAlgClosed (ResidueField R)]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (pb : IsPullback G (Z ↘ Spec (.of R))
    (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)))
  (hs : Function.RightInverse (algebraMap (ResidueField R) R) (residue R))
  (z : Fin n → (Spec (.of R) ⟶ Z)) [∀ i, IsClosedImmersion (z i)]
  (hz : ∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _)
  (o : Spec (.of (ResidueField R)))
  (dist : Function.Injective (fun i => z i (closedPoint R o)))
  (W : BlowupTower Z n Y) (rel : InOrder (fun i => (z i).ker) W)
  (ord : InOrder (fun i => (z i).ker.comap (centralMap pb (closedPoint R) (coefficient_closed hs))) T)

include base hz dist rel ord in
/-- The first two assertions for any ordered blow-up of disjoint
sections. No frame, first-order freedom, log criterion, or extension
of marked classes is an input. -/
theorem ordered_plane_directions :
    let p := W.toBase ≫ Z ↘ Spec (.of R)
    IsProper p ∧ ∃ (_ : Smooth p) (r : X ⟶ Y) (hT : IsRegularPointTower _ T)
      (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R)),
    TowerMarks (ResidueField R) r T ∧
    let H := marked_plane (ResidueField R) hV T hT
    letI := H.2.1
    letI := H.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    ∀ {J : Type*} [Fintype J] (I : J → X.IdealSheafData)
      [∀ a, IsIntegral (I a).subscheme]
      [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
      (d : ∀ a, (I a).IsEffectiveCartier),
    (∀ a, classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a)) < 0) →
    (Realizes (ResidueField R) (closedPoint R) p b I ↔
      Function.Surjective (normalArrow (ResidueField R) I ∘
        kodairaSpencer (ResidueField R) (closedPoint R) p b)) ∧
    (Realizes (ResidueField R) (closedPoint R) p b I →
    ∃ N : J → InvertibleSheaf Y, (∀ a, Nonempty ((divLine (d a)).obj ≅
      (Scheme.Modules.pullback r).obj (N a).obj)) ∧ ∃ A : ∀ a, SectionModel p (N a),
      SectionBlocks (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
      ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a))) := by
  obtain ⟨hT,sm,proper,r,_,b,marks⟩ := arbitrary_ordered_family hV T G pb (coefficient_closed hs)
    z hz o dist W rel ord
  refine ⟨proper,sm,r,hT,b,marks,?_⟩
  intro _ J f I integral smooth d
  exact plane_directions (algebraMap _ _) hs base _ b I d hV T hT marks
end

end
end EPI.Incidence.SurfaceTrace
