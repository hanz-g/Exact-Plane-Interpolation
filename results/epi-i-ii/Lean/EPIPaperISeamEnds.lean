import EPIPaperISeamIncidence

/-! For each actual intersection point on the seam, test its old endpoint by subscheme membership and its ruling by the local residue of the actual window. -/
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

def OldAt (x : Swift a h) (i : Option (Fin 9)) : Prop :=
  (center V).subschemeι x.val ∈ (ModifiedCentre.branch e (position i)).support

def SheetAt (o : Old a h) (x : Swift a h) (j : Fin 11) : Prop :=
  ∃ p : SpecialNode.Singular e (SpecialNode.fast V), fastEquiv o (Quotient.mk _ p) = x ∧
    SpecialNode.OnSheet V p.val j

include o
theorem old_test (p : SpecialNode.Nodes e (SpecialNode.fast V)) (i : Option (Fin 9)) :
    OldAt (fastEquiv o p) i ↔ oldEnd (SpecialNode.fastLabel V p) = i :=
  is_endpoint V h.apart _ _

theorem sheet_test (l : LabelFrame.Atlas V) (p : SpecialNode.Nodes e (SpecialNode.fast V))
    (j : Fin 11) : SheetAt o (fastEquiv o p) j ↔ bridgeEnd (SpecialNode.fastLabel V p) = j := by
  constructor
  · rintro ⟨q,u,m⟩
    obtain rfl := (fastEquiv o).injective u
    exact (SpecialNode.fast_tag V l q j).mp m
  refine Quotient.inductionOn p ?_
  exact fun q m => ⟨q,rfl,(SpecialNode.fast_tag V l q j).mpr m⟩

theorem ends (l : LabelFrame.Atlas V) (x : Swift a h) :
    (∃! i, OldAt x i) ∧ (∃! j, SheetAt o x j) := by
  obtain ⟨p,rfl⟩ := (fastEquiv o).surjective x
  exact ⟨⟨_,(old_test o p _).mpr rfl,fun i t => ((old_test o p i).mp t).symm⟩,
    ⟨_,(sheet_test o l p _).mpr rfl,fun j t => ((sheet_test o l p j).mp t).symm⟩⟩

end
end EPI.Incidence.Coble.OldNodes
