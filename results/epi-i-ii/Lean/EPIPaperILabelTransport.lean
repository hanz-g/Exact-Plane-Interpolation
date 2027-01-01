import EPIPaperILabelledCut

/-! The same ordered reduced subscheme on either curve. Equality of point ideals over a field determines the actual section. -/
namespace EPI.Incidence.Coble.OldNodes
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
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

variable {X Y : Scheme.{u}} {α : Type} [Fintype α]
variable {b : X ⟶ SpecOf K} {J : X.IdealSheafData}

variable {p : α → (SpecOf K ⟶ X)}

theorem section_eq {p q : SpecOf K ⟶ X} [IsClosedImmersion q]
    (hp : p ≫ b = 𝟙 _) (hq : q ≫ b = 𝟙 _) (e : p.ker = q.ker) : p = q := by
  let l := IsClosedImmersion.lift q p e.ge
  have a : l ≫ q = p := IsClosedImmersion.lift_fac _ _ _
  have r : l = 𝟙 _ := by
    calc
      l = l ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = 𝟙 _ := by rw [← hq,← Category.assoc,a,hp,hq]
  rw [← a,r,Category.id_comp]

theorem Cut.switch {Z : Scheme.{u}} {g : Z ⟶ SpecOf K}
    (f : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion j]
    (e : f ≫ g = b) (c : Cut b (j.ker.comap f) p) :
    ∃ q : α → (SpecOf K ⟶ Y), (∀ i, q i ≫ j = p i ≫ f) ∧ Cut (j ≫ g) (f.ker.comap j) q := by
  have h := c.image f g e
  rw [map_comap_of_isClosedImmersion] at h
  have w := h.pull j le_sup_left
  rw [comap_sup,Scheme.Hom.comap_ker_self,bot_sup_eq] at w
  exact w

theorem Cut.switch_sub {Z : Scheme.{u}} {g : Z ⟶ SpecOf K}
    (f : X ⟶ Z) (D : Z.IdealSheafData) [IsClosedImmersion f] (e : f ≫ g = b)
    (c : Cut b (D.comap f) p) :
    ∃ q : α → (SpecOf K ⟶ D.subscheme), (∀ i, q i ≫ D.subschemeι = p i ≫ f) ∧
      Cut (D.subschemeι ≫ g) (f.ker.comap D.subschemeι) q :=
  Cut.switch f D.subschemeι e (by rw [ker_subschemeι];exact c)

end
end EPI.Incidence.Coble.OldNodes
