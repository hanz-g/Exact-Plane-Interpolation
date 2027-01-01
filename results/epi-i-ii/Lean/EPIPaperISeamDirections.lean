import EPIPaperIModifiedOneFamily

/-! The center restricted to an exceptional line is the radial constant term of the very expansion used in the node calculation. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open MvPolynomial EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.SeamAffine EPI.Incidence.Coble.PlaneBlowup
variable [CharZero K] [IsAlgClosed K]
variable {i : Fin 2} {j : Ten} {B : Polys (PowerSeries K)}
variable {r : ℕ} {D : Expansion K 11}
variable (d : Separated (specialList e)) (L : ProjectiveMarks.Window (specialList e) j)

theorem center_chart (c : MarkChanges V W)
    (u : Transition V.more.affineFast D (radial (W j) i) (X 0 ^ 2) B (X 0 ^ r)) :
    (center V).comap (entry d L i) = (principal (residualBase D)).comap (within L i) := by
  have M := radial_center (c.marks j).1 u
  have g : residualBase V.more.affineFast = affine V.equation := V.more.main.1
  rw [g,← TotalFormula.radial_field] at M
  obtain ⟨G,h,k⟩ := TotalFormula.polynomial (n:=ordersOf J)
    (affine_sextic e V.sextic).1.order j i
  have w : G = residualBase D := mul_left_cancel₀
    (pow_ne_zero 2 (MvPolynomial.X_ne_zero (R:=K) 0)) (h.symm.trans M)
  subst G
  exact StrictCurve.on_entry d L i (read V.sextic.degree) h k

theorem center_direction (c : MarkChanges V W)
    (u : Transition V.more.affineFast D (radial (W j) i) (X 0 ^ 2) B (X 0 ^ r)) :
    (center V).comap (inside L i ≫ entry d L i) =
      principal (ExceptionalLine.cut K (residualBase D)) := by
  rw [comap_comp,center_chart d L c u,← comap_comp,inside_within,zeroLine,Hypersurface.pull]

end
end EPI.Incidence.Coble.ModifiedCentre
