import EPIPaperIRulingAttached

/-! Every local point of a finite split closed subscheme factors through one labeled component. -/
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

open EPI.Incidence.Coble.OldNodes (CopiesOf inj)
variable {α : Type} {D : X.IdealSheafData} {c : α → (SpecOf K ⟶ X)}
variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem of_split (w : CopiesOf K α ≅ D.subscheme)
    (a : ∀ i, inj K i ≫ w.hom ≫ D.subschemeι = c i)
    (z : SpecOf R ⟶ X) (h : D ≤ z.ker) : ∃ i, (c i).ker ≤ z.ker := by
  let y := IsClosedImmersion.lift D.subschemeι z (D.ker_subschemeι.le.trans h)
  obtain ⟨i,g,m⟩ := lift_open (sigmaOpenCover (fun _ : α => SpecOf K)) (y ≫ w.inv)
  change α at i
  change SpecOf R ⟶ SpecOf K at g
  change g ≫ inj K i = y ≫ w.inv at m
  refine ⟨i,?_⟩
  have v : g ≫ c i = z := by
    rw [← a i,← Category.assoc,m,Category.assoc,w.inv_hom_id_assoc]
    exact IsClosedImmersion.lift_fac _ _ _
  exact (Scheme.Hom.le_ker_comp g _).trans (congrArg Scheme.Hom.ker v).le

theorem Sections.through (s : Sections J I b f) [IsClosedImmersion b]
    [IsSeparated J.blowupToBase] {z : SpecOf R ⟶ J.blowup} {i j : Fin n}
    (m : (f i).ker ≤ z.ker) (p : (f j).ker ≤ z.ker) : i = j := by
  by_contra h
  have := s.closed
  have r (k : Fin n) (w : (f k).ker ≤ z.ker) :
      z (IsLocalRing.closedPoint R) ∈ Set.range (f k) := by
    refine ⟨IsClosedImmersion.lift (f k) z w (IsLocalRing.closedPoint R),?_⟩
    exact congrArg (fun g : SpecOf R ⟶ J.blowup => g (IsLocalRing.closedPoint R))
      (IsClosedImmersion.lift_fac (f k) z w)
  exact Set.disjoint_left.mp (s.disjoint h) (r _ m) (r _ p)

end
end EPI.Incidence.Coble.RulingPoint
