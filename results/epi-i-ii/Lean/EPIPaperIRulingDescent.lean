import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import EPIPaperIRulingCertificates

/-! Descent by testing the two geometric labels on the closed points of the reduced base. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

set_option backward.isDefEq.respectTransparency.types false in
theorem ext_over [IsAlgClosed K] [AlgebraicGeometry.IsReduced X]
    (φ : X ⟶ SpecOf K) [LocallyOfFiniteType φ] (i : Y ⟶ U) [IsSeparated i]
    {a b : X ⟶ Y} (l : a ≫ i = b ≫ i)
    (h : ∀ x : SpecOf K ⟶ X, x ≫ φ = 𝟙 _ → x ≫ a = x ≫ b) : a = b := by
  have : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace φ
  refine ext_of_fromSpecResidueField_eq a b i (Set.univ ∩ closedPoints X) ?_ ?_ l
  · rw [dense_iff_closure_eq,JacobsonSpace.closure_inter_closedPoints_eq_closure
      isOpen_univ.isLocallyClosed,closure_univ]
  intro x hx
  rw [← cancel_epi (Spec.map (residueFieldIsoBase φ x hx.2).hom),← Category.assoc,← Category.assoc]
  exact h (pointOfClosedPoint φ x hx.2) (pointOfClosedPoint_comp φ x hx.2)

def Unambiguous (t : Tags K J n) :=
  ∀ {k : SpecOf K ⟶ U} {z : SpecOf K ⟶ J.blowup} {i j : Fin n}, t i k z → t j k z → i = j

theorem swift_unambiguous [CharZero K] (e : FieldOfDefinition →+* K) :
    Unambiguous (swiftTags J O I L e) := fun h g => mark_unique h g

theorem gentle_unambiguous : Unambiguous (gentleTags K J) :=
  fun _ _ => Subsingleton.elim _ _

theorem Certified.pick (a : Certified I t b φ f) (h : Unambiguous t)
    {x : SpecOf K ⟶ X} (k : x ≫ φ = 𝟙 _) {z : SpecOf K ⟶ J.blowup}
    (l : z ≫ J.blowupToBase = x ≫ b) (m : I ≤ z.ker)
    {j : Fin n} (u : t j (x ≫ b) z) : z = x ≫ f j := by
  obtain ⟨i,rfl,_⟩ := a.fibers x z l m
  rw [h u (a.label x k i)]

end
end EPI.Incidence.Coble.RulingPoint
