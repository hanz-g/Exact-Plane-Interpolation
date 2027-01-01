import EPIPaperISeamEquivalence

/-! Read the old endpoint of an actual seam point from the ideal of the old component, independently of its chart. -/
namespace EPI.Incidence.Coble.OldNodes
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
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

open EPI.Incidence.Coble.ModifiedCentre (branch)
variable (V : Cover T s)
variable [CharZero K] [IsAlgClosed K]
variable (d : Separated (specialList e))

theorem endpoint (α : Marked.Label) :
    fast V d α (star K) ∈ (factor V (position (oldEnd α))).support := by
  obtain ⟨k,rfl⟩ := order.surjective α
  rcases k with k|⟨r,b⟩
  · change fast V d (k.castAdd 18) (star K) ∈ (factor V (position (oldEnd (k.castAdd 18)))).support
    rw [plane_label,at_anchor,at_first]
    exact ((plane_cut V d).member _).mpr ⟨k,rfl⟩
  change fast V d (Image.label (r,b)) (star K) ∈
    (factor V (position (oldEnd (Image.label (r,b))))).support
  rw [older_label,at_branch,at_later]
  exact ((older_cut V d r).member _).mpr ⟨b,rfl⟩

theorem is_endpoint (α : Marked.Label) (j : Option (Fin 9)) :
    (center V).subschemeι (fast V d α (star K)) ∈
      (ModifiedCentre.branch e (position j)).support ↔ oldEnd α = j := by
  have r : fast V d α (star K) ∈ (factor V (position j)).support ↔
      (center V).subschemeι (fast V d α (star K)) ∈
        (ModifiedCentre.branch e (position j)).support := by
    rw [factor,support_comap];rfl
  rw [← r]
  refine ⟨fun h => ?_,fun h => by rw [← h];exact endpoint V d α⟩
  by_contra n
  have b := disjoint_iff.mp (sup_eq_top_iff_disjoint_support.mp (apart V d (position.injective.ne n)))
  have a : fast V d α (star K) ∈ (factor V (position (oldEnd α))).support ⊓
      (factor V (position j)).support := ⟨endpoint V d α,h⟩
  rw [b] at a
  exact a

end
end EPI.Incidence.Coble.OldNodes
