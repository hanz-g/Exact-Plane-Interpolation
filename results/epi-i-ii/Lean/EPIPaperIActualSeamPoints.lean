import EPIPaperICutScheme

/-! Both actual strict transforms meet the same projective seam in split reduced schemes, with their intrinsic node labels. -/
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

include o

theorem labelled :
    Cut (ground V) ((swiftStrict V t).comap (seam a h)) (fast V h.apart) ∧
    Cut (ground V) ((gentleStrict V t).comap (seam a h)) (slow V h.apart) := by
  rw [o.seam_ideals.1,o.seam_ideals.2]
  exact ⟨fast_cut V h.apart,slow_cut V h.apart⟩

theorem card :
    Nat.card ↥((swiftStrict V t).comap (seam a h)).support = 22 ∧
    Nat.card ↥((gentleStrict V t).comap (seam a h)).support = 2 := by
  rw [(labelled o).1.size,(labelled o).2.size]
  decide

theorem schemes :
    (∃ f : CopiesOf K Marked.Label ≅ ((swiftStrict V t).comap (seam a h)).subscheme,
       ∀ i, inj K i ≫ f.hom ≫ ((swiftStrict V t).comap (seam a h)).subschemeι = fast V h.apart i) ∧
    (∃ f : CopiesOf K Bool ≅ ((gentleStrict V t).comap (seam a h)).subscheme,
       ∀ i, inj K i ≫ f.hom ≫ ((gentleStrict V t).comap (seam a h)).subschemeι = slow V h.apart i) :=
  ⟨⟨(labelled o).1.scheme,(labelled o).1.section⟩,⟨(labelled o).2.scheme,(labelled o).2.section⟩⟩

end
end EPI.Incidence.Coble.OldNodes
