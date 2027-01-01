import EPIPaperITwoIntrinsic

/-! A closed immersion preserves the number of geometric points of a closed subscheme. -/
namespace EPI.Incidence.Coble.TwoBranches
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
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

theorem image_support (I : X.IdealSheafData) (f : X ⟶ Y) [IsClosedImmersion f] :
    ((I.map f).support : Set Y) = f '' I.support := by
  rw [support_map,TopologicalSpace.Closeds.coe_closure,
    (f.isClosedMap _ I.support.isClosed).closure_eq]

def change_set {α : Type u} {s t : Set α} (h : s = t) : ↥s ≃ ↥t := by
  subst t
  exact Equiv.refl _

def move_points (I : X.IdealSheafData) (f : X ⟶ Y) [IsClosedImmersion f] :
    ↥I.support ≃ ↥(I.map f).support :=
  (Equiv.Set.image f I.support f.injective).trans (change_set (image_support I f).symm)

def read_points (h : I ≤ J) :
    {y : I.subscheme // I.subschemeι y ∈ J.support} ≃ ↥J.support := by
  have e : I.subschemeι '' (I.subschemeι ⁻¹' (J.support : Set X)) = (J.support : Set X) := by
    rw [Set.image_preimage_eq_inter_range,range_subschemeι,Set.inter_eq_left]
    exact support_antitone h
  exact (Equiv.Set.image I.subschemeι _ I.subschemeι.injective).trans (change_set e)

end
end EPI.Incidence.Coble.TwoBranches
