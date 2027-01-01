import EPIPaperIThicknessSpecialize

/-! A proper flat closed family cut out on a two-component central fibre. All hypotheses are scheme-theoretic. -/
namespace EPI.Incidence.Coble.Thickness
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
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
open scoped nonZeroDivisors
variable {D O E : X.IdealSheafData}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {p : X ⟶ SpecOf (PowerSeries K)}

abbrev baseMap (D : X.IdealSheafData) (p : X ⟶ SpecOf (PowerSeries K)) :=
  D.subschemeι ≫ p

abbrev axis (D I : X.IdealSheafData) (y : D.subscheme) :=
  (I.comap D.subschemeι).stalkIdeal y

structure Family (p : X ⟶ SpecOf (PowerSeries K)) (D O E : X.IdealSheafData) : Prop where
  proper : IsProper (baseMap D p)
  flat : Flat (baseMap D p)
  divisor : (principal (PowerSeries.X : PowerSeries K)).comap p = O * E
  first : Pieces (D ⊔ O) (Line K)
  second : Pieces (D ⊔ E) (Line K)
  nodes : Pieces ((D ⊔ O) ⊔ (D ⊔ E)) (SpecOf K)

theorem Family.product (c : Family p D O E) (y : D.subscheme) :
    ∃ a b, ProductAt (axis D O y) (axis D E y) (time (baseMap D p) y) a b := by
  have := c.flat
  refine exact_product ?_ (time_regular _ y)
  rw [← parameter,baseMap,comap_comp,c.divisor,comap_mul,stalkIdeal_mul]

theorem Family.regular (c : Family p D O E) : TauCeti.AlgebraicGeometry.IsRegular D.subscheme := by
  have := c.proper
  have := LocallyOfFiniteType.isLocallyNoetherian (baseMap D p)
  refine from_closed (baseMap D p) fun y h => ?_
  obtain ⟨a,b,q⟩ := c.product y
  exact lift_union q (time_nonunit h) (line_on_cut c.first y) (line_on_cut c.second y)

end
end EPI.Incidence.Coble.Thickness
