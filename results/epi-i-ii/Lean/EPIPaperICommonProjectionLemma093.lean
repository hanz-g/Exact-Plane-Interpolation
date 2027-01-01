import EPIPaperICommonNefRationalCase
import EPIPaperICommonNefFullCone
import EPI.CobleFamily
import EPI.CoblePosition

/-! Paper I, Lemma 2.3. Every effective class on the actual surface and all geometric generic
fibres. Exclude arithmetic genus zero at square minus two. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}
open TauCeti.AlgebraicGeometry (projectiveLine)
attribute [local instance] overClosed
variable {B : Div} {C : (general v).IdealSheafData}

section
/-! The projection bound excludes all integral genus-zero curves of square minus two. -/
/-- Adjunction in the two coordinates relevant to the null cone. -/
theorem geometric_pairing [IsAlgClosed K] [IsIntegral C.subscheme]
    (c : C.IsEffectiveCartier) (e : divisor c = signed i B) :
    classIntersectionNumber K (general v) (divisor c) (divisor c) = Coble.norm B ∧
    2 * (curveGenus K C.subscheme : ℤ) = Coble.norm B + Kdot B + 2 := by
  constructor
  · rw [e,signed_intersection]
    rfl
  rw [← adjunction i c e,signed_twice,Coble.norm_neg,Kdot,pair_neg,sub_neg_eq_add]
  rfl

include i

/-- The projection bound already excludes *every* integral arithmetic-genus
zero curve of square minus two, without having to turn its prime ideal into
an irreducible plane equation. -/
theorem no_genus_zero_root [IsAlgClosed K] [Infinite K] [IsIntegral C.subscheme]
    (p : ProjectionBound v) (c : C.IsEffectiveCartier) (z : curveGenus K C.subscheme = 0) :
    classIntersectionNumber K (general v) (divisor c) (divisor c) ≠ -2 := by
  obtain ⟨B,h,e⟩ := divisor_coordinates i c
  obtain ⟨b,l⟩ := geometric_pairing i c e
  rw [b]
  intro a
  exact p.no_root (a:=B) ⟨by omega,a⟩ h

theorem no_projective_line_root [IsAlgClosed K] [Infinite K] [IsIntegral C.subscheme]
    (p : ProjectionBound v) (c : C.IsEffectiveCartier)
    (r : C.subscheme ≅ projectiveLine K) [r.hom.IsOver (Spec (.of K))] :
    classIntersectionNumber K (general v) (divisor c) (divisor c) ≠ -2 :=
  no_genus_zero_root i p c (genus_zero r)
end

section
/-! Pass from integral coordinates to every effective class of the blow-up. -/
variable {L : LineBundleClass (general v)}

/-- Projection in the Picard group, with the canonical class in the
marking. Multiplication and integer powers are tensor product and twist. -/
def picProjection (i : Function.Injective v) (L : LineBundleClass (general v)) :=
  L * signed i canonical ^ classIntersectionNumber K (general v) L (signed i canonical)

theorem picProjection_signed (D : Div) :
    picProjection i (signed i D) = signed i (projection D) := by
  rw [picProjection,signed_intersection,projection,signed_add,signed_scale]
  rfl

def FutureOrZero (i : Function.Injective v) (M : LineBundleClass (general v)) : Prop :=
  classIntersectionNumber K (general v) M (signed i canonical) = 0 ∧
    (M = 1 ∨ (0 ≤ classIntersectionNumber K (general v) M M ∧
      0 < classIntersectionNumber K (general v) M (signed i Coble.plane)))

theorem projected_class (p : ProjectionBound v) (h : Effective v B) :
    FutureOrZero i (picProjection i (signed i B)) := by
  rw [picProjection_signed,FutureOrZero,signed_intersection,signed_intersection,signed_intersection]
  refine ⟨Coble.orthogonal B,?_⟩
  rcases (p h).cone with z | ⟨t,r⟩
  · exact Or.inl (by rw [z,signed_zero])
  right
  exact ⟨r,by simpa [Coble.plane,Coble.pair] using t⟩

theorem projected_bundle [Infinite K] (p : ProjectionBound v) (h : 0 < betti K L 0) :
    FutureOrZero i (picProjection i L) := by
  obtain ⟨B,rfl⟩ := signed_surjective i L
  exact projected_class i p ((effective_iff_sections i B).mpr h)

theorem projected_divisor [Infinite K] (p : ProjectionBound v) (c : C.IsEffectiveCartier) :
    FutureOrZero i (picProjection i (divisor c)) :=
  projected_bundle i p (section_signed i c)
end

section
/-! Projection bounds for effective Picard classes, Weil divisors and all integral curves. -/
/-- The full conclusion on the marked surface. The effective classes run
through the Picard group. In the curve assertion the genus is computed on
the actual integral closed subscheme. -/
structure ProjectionConclusion {K : Type u} [Field K] {v : Ten → K × K}
    [Infinite K] (i : Function.Injective v) : Prop where
  classes : ∀ L : LineBundleClass (general v), 0 < betti K L 0 →
      FutureOrZero i (picProjection i L)
  divisors : ∀ D : SchemeWeilDivisor (general v), 0 ≤ D →
      FutureOrZero i (picProjection i (weilClass i D).toMul)
  curves : ∀ C : (general v).IdealSheafData, ∀ c : C.IsEffectiveCartier,
      IsIntegral C.subscheme → curveGenus K C.subscheme = 0 →
      classIntersectionNumber K (general v) (divisor c) (divisor c) ≠ -2
  primes : ∀ x : CodimensionOnePoint (general v), curveGenus K (closureIdeal x).subscheme = 0 →
      classIntersectionNumber K (general v) (divisor (codim_cartier i x))
        (divisor (codim_cartier i x)) ≠ -2

theorem projection_conclusion [IsAlgClosed K] [Infinite K] (p : ProjectionBound v) :
    ProjectionConclusion i := by
  refine ⟨fun _ h => projected_bundle i p h,?_,?_,?_⟩
  · intro D t
    rw [← vector_eq_signed]
    exact projected_class i p (effective_vector i D t)
  · intro C c h
    exact no_genus_zero_root i p c
  intro x z
  have : IsIntegral (closureIdeal x).subscheme := by unfold closureIdeal; infer_instance
  exact no_genus_zero_root i p (codim_cartier i x) z
end

section
/-! Paper I, Lemma 2.3 on the actual blow-up and geometric generic fibres of arbitrary marked families. -/
variable {S : Type*} [CommRing S] {L : Type*} [Field L]

/-- Separation persists over every field containing the coefficient
ring, including an algebraic closure of the generic field. -/
theorem separated_generic_marks (w : Ten → S × S) (r : S →+* K)
    (sep : Function.Injective (Coble.fiber r w)) (g : S →+* L)
    (j : Function.Injective g) : Function.Injective (Coble.fiber g w) := by
  intro a b h
  apply sep
  exact Prod.ext (congrArg r (j (congrArg Prod.fst h))) (congrArg r (j (congrArg Prod.snd h)))

/-- Lemma 2.3. An affine neighborhood of the special point suffices.
No smoothness of the integral base, one-parameter assumption, or very
generality of the generic point is needed. -/
theorem lemma_2_3 [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (e : FieldOfDefinition →+* K) (w : Ten → S × S) (r : S →+* K)
    (c : Coble.fiber r w = site (Marked.point e)) (g : S →+* L) (j : Function.Injective g) :
    ProjectionConclusion (sites_injective e) ∧
    ∃ sep : Function.Injective (Coble.fiber g w), ProjectionConclusion sep := by
  have t : Function.Injective (Coble.fiber r w) := by rw [c]; exact sites_injective e
  exact ⟨projection_conclusion _ (sample_bound e),separated_generic_marks w r t g j,
    projection_conclusion _ (geometric_generic e w r c g j)⟩

theorem complex_projection_conclusion :
    ProjectionConclusion (sites_injective (Marked.embed ℂ)) :=
  projection_conclusion _ (sample_bound _)
end

end
end EPI.Incidence.Coble.GeometricNef
