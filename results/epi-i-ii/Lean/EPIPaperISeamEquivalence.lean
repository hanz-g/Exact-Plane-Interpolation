import EPIPaperISeamWindows

/-! The node quotient is the full topological support of the actual scheme-theoretic seam intersection, with a coordinate compatibility for every representative. -/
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

open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
variable [CharZero K] [IsAlgClosed K]
variable {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ BlowCenter.Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t} (o : Old a h)

abbrev Swift (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  ↥((swiftStrict V t).comap (seam a h)).support
abbrev Gentle (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  ↥((gentleStrict V t).comap (seam a h)).support

def fastEquiv (o : Old a h) : SpecialNode.Nodes e (SpecialNode.fast V) ≃ Swift a h :=
  (SpecialNode.fastLabel V).trans (labelled o).1.labels

def slowEquiv (o : Old a h) : SpecialNode.Nodes e (SpecialNode.slow V) ≃ Gentle a h :=
  (SpecialNode.slowLabel V).trans (labelled o).2.labels

include o

theorem at_fast (p : SpecialNode.Singular e (SpecialNode.fast V)) :
    ∃ q : SpecOf K ⟶ (center V).subscheme,
      q (star K) = (fastEquiv o (Quotient.mk _ p)).val ∧ q ≫ ground V = 𝟙 _ ∧
      Presents h.apart (q ≫ (center V).subschemeι) p.val :=
  ⟨fast V h.apart (SpecialNode.fastLabel V (Quotient.mk _ p)),rfl,
    (labelled o).1.ground _,fast_window V h.apart p⟩

theorem at_slow (p : SpecialNode.Singular e (SpecialNode.slow V)) :
    ∃ q : SpecOf K ⟶ (center V).subscheme,
      q (star K) = (slowEquiv o (Quotient.mk _ p)).val ∧ q ≫ ground V = 𝟙 _ ∧
      Presents h.apart (q ≫ (center V).subschemeι) p.val :=
  ⟨slow V h.apart (SpecialNode.slowLabel V (Quotient.mk _ p)),rfl,
    (labelled o).2.ground _,slow_window V h.apart p⟩

end
end EPI.Incidence.Coble.OldNodes
