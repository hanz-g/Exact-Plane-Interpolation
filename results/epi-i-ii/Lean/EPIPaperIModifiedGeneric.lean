import EPIPaperIModifiedDisjoint
import EPIPaperIModifiedSquare

/-! Both geometric generic curves, including their actual embeddings, survive the second blowup in a common Cartesian diagram. -/
namespace EPI.Incidence.Coble.ModifiedFamily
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

attribute [local instance 2100] Field.toCommRing
open EPI.Incidence.Coble.FiberEquation

structure Unchanged (V : Cover T s) (t : central e ⟶ Surface W) : Prop where
  diagram :
    ∃ l : Surface (coordsOf v) ⟶ AlphaActualSecond V t,
      IsPullback l (family (coordsOf v))
        (alphaActualSecondProjection V t ≫ family W) (PlaneBase.ofRing (genericMap K)) ∧
      (∃ p, IsPullback (curve v 67 f).subschemeι p l
        (modified (alphaActualSecondCenter V t) (fastIdeal V W))) ∧
      (∃ q, IsPullback (curve v 6 s).subschemeι q l
        (modified (alphaActualSecondCenter V t) (slowIdeal V W)))

theorem unchanged (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t) : Unchanged V t := by
  obtain ⟨g,o,p,q⟩ := a.geometric.comparison
  have z := avoids V h o
  obtain ⟨l,b⟩ := away _ g z
  refine ⟨l,?_,cartesian _ b z p,cartesian _ b z q⟩
  simpa only [Category.id_comp] using b.flip.paste_vert o.square

end
end EPI.Incidence.Coble.ModifiedFamily
