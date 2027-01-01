import EPIPaperIAlgebraicGermFunctionField

/-! Finitely many differences suffice to separate the marks on one open neighborhood. -/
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

open EPI.Incidence.Coble.MarkedSmooth (Local)
open EPI.Incidence.Implicit
variable {β : Type} {x : Input → K} {G : β → Expression Input}
variable {ρ : RingAt G x →+* K} {σ : Local ρ →+* PowerSeries K}

theorem open_marks {Z : Ten → Fin 2 → A} (π : A →+* B)
    (d : Separated (PlaneBase.change π Z)) :
    ∃ g : A, IsUnit (π g) ∧
      Separated (PlaneBase.change (algebraMap A (Localization.Away g)) Z) := by
  classical
  let I := {l : Ten × Ten // l.1 ≠ l.2}
  choose k h using fun j : I => d j.property
  let f : I → A := fun j => Z j.val.2 (k j) - Z j.val.1 (k j)
  have a (j : I) : IsUnit (π (f j)) := by
    unfold f
    rw [map_sub]
    exact h j
  have p (U : Finset I) : IsUnit (π (∏ j ∈ U, f j)) := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert b r hm ih =>
      rw [Finset.prod_insert hm,map_mul]
      exact (a b).mul ih
  let g := ∏ j, f j
  refine ⟨g,p _,?_⟩
  intro i j ne
  let z : I := ⟨(i,j),ne⟩
  let u := algebraMap A (Localization.Away g)
  have v : f z ∣ g := Finset.dvd_prod_of_mem f (Finset.mem_univ _)
  refine ⟨k z,?_⟩
  change IsUnit (u (Z j (k z)) - u (Z i (k z)))
  rw [← map_sub]
  exact isUnit_of_dvd_unit (map_dvd u v) (IsLocalization.Away.algebraMap_isUnit g)

end
end EPI.Incidence.Coble.AlgebraicGerm
