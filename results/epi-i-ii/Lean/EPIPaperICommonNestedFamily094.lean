import EPIPaperICommonNestedTangentVectors094
import EPIPaperICommonNormalDirectionsNegative093

/-! I 2.6. Equation (2.2) for a given smooth family with negative curves on the central fibre. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. The actual Kodaira-Spencer boundary and embedded extensions on one central scheme. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Flat p]
  [X.Over (Spec (.of K))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (v : Directions K s)

instance centre_closed : IsClosedImmersion (inclusion K p v b) :=
  (dual_model (K:=K) (f:=projection K p v) (fibre_square K p v b)).1

def directionParameter : Parameter (inclusion K p v b) :=
  epsilon K (π:=projection K p v) (fibre_square K p v b)

theorem direction_induced :
    Induced (inclusion K p v b) (parameterOn K (projection K p v))
      (directionParameter K s p b v) :=
  epsilon_induced K (π:=projection K p v) (fibre_square K p v b)

variable [Smooth (X ↘ Spec (.of K))]

/-- The boundary of one in the dual of the differential sequence
of the family pulled back along v. -/
def kodairaSpencer [LocallyOfFinitePresentation p] : Directions K s → Cohomology (tangent K X) 1 :=
  fun v => ksClass K (surface K (inclusion K p v b) (directionParameter K s p b v))

def conormalExtension (I : X.IdealSheafData) : conormalRows I :=
  curve K (inclusion K p v b) (directionParameter K s p b v) I

theorem central_compatibility (I : X.IdealSheafData) :
    CotangentDiagram K I (surface K (inclusion K p v b) (directionParameter K s p b v))
      (conormalExtension K s p b v I) :=
  actual_diagram K _ _ I
end

section
/-! Paper I, Proposition 2.6. The simultaneous criterion on the entire tangent space of the given family. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Flat p]
  [X.Over (Spec (.of K))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  [Smooth (X ↘ Spec (.of K))] {J : Type*} (C : J → X.IdealSheafData)

/-- One tangent vector simultaneously realizes all prescribed extensions.
Equivalence here fixes the generator and the conormal quotient. -/
def Realizes : Prop :=
  ∀ T : ∀ a, conormalRows (C a), ∃ v : Directions K s, ∀ a,
    ∃! e, (conormalExtension K s p b v (C a)).Fixed (T a) e

variable [LocallyOfFinitePresentation p] (d : ∀ a, (C a).IsEffectiveCartier)
  (zero : ∀ a, Subsingleton (Cohomology (normal (C a)) 0))
include d zero

/-- Proposition 2.6, equivalence (2.2), in functor-of-points form. -/
theorem family_2_2 :
    Realizes K s p b C ↔
    Function.Surjective (normalArrow K C ∘ kodairaSpencer K s p b) :=
  dual_directions K C d zero (fun v : Directions K s => total K p v)
    (fun v => projection K p v) (fun v => inclusion K p v b) (fun v => fibre_square K p v b)

/-- Neither the infinitesimal families nor their extension classes
are additional inputs to the simultaneous log-tangent criterion. -/
theorem family_log [Fintype J] (snc : ∀ x, CrossingsAt K C x)
    (h₂ : Subsingleton (Cohomology (tangent K X) 2))
    (surj : Function.Surjective (kodairaSpencer K s p b)) :
    Realizes K s p b C ↔ Subsingleton (Cohomology (logTangent K C) 2) :=
  (family_2_2 K s p b C d zero).trans
    (log_cartier_criterion K C h₂ _ d snc surj)
end

section
/-! Paper I, Proposition 2.6. Simultaneous realization is equivalent to (2.2) for the given family and negative curves. -/
open TauCeti.AlgebraicGeometry.Chow EPI.Incidence.Coble.SectionCurve
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Smooth p]
  [X.Over (Spec (.of K))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  [Smooth (X ↘ Spec (.of K))] {J : Type*} (C : J → X.IdealSheafData)
  [X.IsProjectiveOver K]
  [∀ a, IsIntegral (C a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((C a).subscheme ↘ Spec (.of K))]
  (d : ∀ a, (C a).IsEffectiveCartier)
  (negative : ∀ a, classIntersectionNumber K X (divisor (d a)) (divisor (d a)) < 0)

include negative

/-- First assertion of I.2.6 on any smooth projective central
scheme, without any restriction on intersections of different curves. -/
theorem negative_2_2 :
    Realizes K s p b C ↔
    Function.Surjective (normalArrow K C ∘ kodairaSpencer K s p b) :=
  family_2_2 K s p b C d (fun a => negative_normal (d a) (negative a))

theorem negative_log [Fintype J] (snc : ∀ x, CrossingsAt K C x)
    (h₂ : Subsingleton (Cohomology (tangent K X) 2))
    (surj : Function.Surjective (kodairaSpencer K s p b)) :
    Realizes K s p b C ↔ Subsingleton (Cohomology (logTangent K C) 2) :=
  family_log K s p b C d (fun a => negative_normal (d a) (negative a)) snc h₂ surj
end

end
end EPI.Incidence.NormalDirections.Nested
