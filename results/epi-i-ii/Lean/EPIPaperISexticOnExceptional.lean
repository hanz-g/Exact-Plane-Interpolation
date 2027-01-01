import EPIPaperIReducedPoints

/-! All ten scheme-theoretic intersections with the central sextic consist of exactly two disjoint reduced points over the marked ground field. -/
namespace EPI.Incidence.Coble.MarkLine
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
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull opposite)

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom pivot free)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Torsion
open EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Coble.Hypersurface (principal)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Saturation EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FiberEquation

theorem two_points {u : Bool → Fin 2 → K} (a : wedge (u false) (u true) ≠ 0) :
    Points (ProjCoordinates.ground K 1) (linear (u false) * linear (u true)) Bool := by
  choose p c l m using fun b => reduced (FastContacts.vector_nonzero a b)
  have w : _root_.Pairwise (fun i j => (p i).ker ⊔ (p j).ker = ⊤) := by
    intro i j n
    rw [← m,← m]
    cases i <;> cases j
    · exact (n rfl).elim
    · exact apart a
    · rw [sup_comm]; exact apart a
    exact (n rfl).elim
  refine ⟨p,fun b => ⟨c b,l b⟩,w,?_⟩
  rw [← Points.product w,Fintype.prod_bool,← m,← m]
  exact mul_comm _ _

variable [CharZero K] [IsAlgClosed K]

theorem two_on_line (V : Cover T s) (d : Separated (specialList e))
    (N : Neighborhoods (specialList e)) (j : Ten) :
    Points (ProjCoordinates.ground K 1) ((FiberEquation.center V).comap (directionMap d N j)) Bool := by
  rw [center_two]
  exact two_points (tangent_det e j)

theorem two_on_surface (V : Cover T s) (d : Separated (specialList e)) (j : Ten) :
    Points (family (specialList e))
      (FiberEquation.center V ⊔ ExceptionalWeight.point (specialList e) j) Bool := by
  let N := chooseAll d
  have a : (directionMap d N j).ker = ExceptionalWeight.point (specialList e) j := by
    rw [directionMap,Scheme.Hom.ker_comp_of_isIso,incl,ker_subschemeι]
  have h : IsClosedImmersion (directionMap d N j) := by unfold directionMap; infer_instance
  rw [← a]
  exact (two_on_line V d N j).cut _ _ (by rw [directionMap,Category.assoc,ground])

end
end EPI.Incidence.Coble.MarkLine
