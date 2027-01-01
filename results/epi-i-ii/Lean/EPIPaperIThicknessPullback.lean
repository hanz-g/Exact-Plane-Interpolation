import EPIPaperIThicknessSmoothGeneric

/-! Use the actual closed-immersion presentation of the strict transform and its given generic comparison square. -/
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

open EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.PlaneBase (ofRing)

theorem transfer (m : Y ⟶ X) [IsClosedImmersion m] (w : D = m.ker)
    (q : IsProper (m ≫ p)) (f : Flat (m ≫ p)) :
    IsProper (baseMap D p) ∧ Flat (baseMap D p) := by
  have e : m.ker = D.subschemeι.ker := w.symm.trans D.ker_subschemeι.symm
  have := IsClosedImmersion.isIso_lift m D.subschemeι e
  have g : baseMap D p = IsClosedImmersion.lift m D.subschemeι e.le ≫ m ≫ p := by
    rw [← Category.assoc,IsClosedImmersion.lift_fac]
  rw [g]
  exact ⟨inferInstance,inferInstance⟩

theorem Family.present (c : Family p D O E) (m : Y ⟶ X) [IsClosedImmersion m]
    (w : D = m.ker) : TauCeti.AlgebraicGeometry.IsRegular Y := by
  have := c.regular
  have e : D.subschemeι.ker = m.ker := D.ker_subschemeι.trans w
  have := IsClosedImmersion.isIso_lift D.subschemeι m e
  exact TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion
    (IsClosedImmersion.lift D.subschemeι m e.le)

theorem Family.smooth [CharZero K] (c : Family p D O E) (m : Y ⟶ X)
    [IsClosedImmersion m] (w : D = m.ker) (q : IsProper (m ≫ p))
    {k : Z ⟶ SpecOf (Geometric K)} {a : Z ⟶ Y}
    (sq : IsPullback a k (m ≫ p) (ofRing (genericMap K))) : Smooth k := by
  have := c.present m w
  exact smooth_geometric sq

end
end EPI.Incidence.Coble.Thickness
