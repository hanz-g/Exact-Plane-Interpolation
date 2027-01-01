import EPIPaperICentralUnion

/-! Identify the intersection of the two pieces with the closed image of the cut on the actual seam. -/
namespace EPI.Incidence.Coble.SpecialUnion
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

open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
variable [CharZero K] [IsAlgClosed K]
variable {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ BlowCenter.Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t} (o : Old a h)

open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ModifiedCentre (branch)

theorem move {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsClosedImmersion p]
    {I : X.IdealSheafData} {J : Y.IdealSheafData} (b : Z ≅ I.subscheme)
    (r : I.map p = J) :
    ∃ q : Z ≅ J.subscheme, q.hom ≫ J.subschemeι = b.hom ≫ I.subschemeι ≫ p := by
  have w : J.subschemeι.ker = (b.hom ≫ I.subschemeι ≫ p).ker := by
    rw [ker_subschemeι,Scheme.Hom.ker_comp_of_isIso,← map_ker,ker_subschemeι,r]
  have := IsClosedImmersion.isIso_lift _ _ w
  exact ⟨asIso (IsClosedImmersion.lift _ _ w.le),IsClosedImmersion.lift_fac _ _ _⟩

theorem seam_closed (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    IsClosedImmersion (seam a h) := by
  have := alpha_actual_old_lift_closed a h
  unfold ModifiedCentre.seam
  infer_instance

theorem join_twice {α : Type*} [SemilatticeSup α] (x y z : α) :
    x ⊔ (y ⊔ z) = (x ⊔ z) ⊔ (x ⊔ y) := by
  simp only [sup_left_comm,sup_comm,sup_left_idem]

theorem overlap (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (D : (AlphaActualSecond V t).IdealSheafData) :
    (D.comap (seam a h)).map (seam a h) =
      (D ⊔ oldIdeal a h) ⊔ (D ⊔ alphaActualSecondExceptionalIdeal V t) := by
  have := alpha_actual_old_lift_closed a h
  have := seam_closed a h
  rw [map_comap_of_isClosedImmersion,ModifiedCentre.seam,← map_ker,ker_subschemeι,
    ← alpha_actual_second_seam_ideal a h,map_comap_of_isClosedImmersion,oldIdeal]
  exact join_twice _ _ _

end
end EPI.Incidence.Coble.SpecialUnion
