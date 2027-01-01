import EPIPaperIAlgebraicGermFullPair

/-! The ten polynomial marks are defined on the curve germ. Their expansions are exactly the ten sections of the formal family. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)

variable {A B : Type u} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f} {V : Cover T s}
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {W : Ten → Fin 2 → PowerSeries K}
open EPI.Incidence.Coble.CenterMeet
attribute [local instance] RingHom.ker_isPrime

def chosen (t : A) (z : Input → A) : Ten → Fin 2 → A :=
  fun j => markCoordinate ((Function.update (decode z).sites 0
    (Smoothing.move t (decode z).velocity)) j)

theorem chosen_map (φ : A →+* B) (t : A) (z : Input → A) :
    PlaneBase.change φ (chosen t z) = chosen (φ t) (φ ∘ z) := by
  funext i j
  change φ (chosen t z i j) = chosen (φ t) (φ ∘ z) i j
  unfold chosen
  rw [← decode_map]
  by_cases b : i = 0
  · subst i
    rw [Function.update_self,Function.update_self]
    fin_cases j <;> exact map_mul _ _ _
  rw [Function.update_of_ne b,Function.update_of_ne b]
  fin_cases j <;> rfl

theorem same_marks [CharZero K] [IsAlgClosed K] (c : Classified V P y W) :
    chosen PowerSeries.X y = W := by
  have q := chosen_map (genericMap K) PowerSeries.X y
  funext j i
  apply generic_inj K
  refine (congrFun (congrFun q j) i).trans ?_
  have t := congrFun (c.toMarkChanges.marks j).2 i
  rw [c.marks_eq] at t
  exact t.symm

theorem separate_reflect {Z : Ten → Fin 2 → A} (σ : A →+* B)
    (u : ∀ x, IsUnit (σ x) → IsUnit x) (a : Separated (PlaneBase.change σ Z)) :
    Separated Z := by
  intro i j b
  obtain ⟨k,h⟩ := a b
  exact ⟨k,u _ (by rw [map_sub];exact h)⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
