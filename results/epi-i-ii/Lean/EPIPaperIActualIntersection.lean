import EPIPaperIIntersectionImage

/-! The scheme intersection of the old union with the whole exceptional part is exactly the marked reduced scheme, for each family. -/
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

open EPI.Incidence.Coble.OldNodes (CopiesOf inj)
abbrev swiftJoin (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  (⨅ j, (swiftPiece a h j).ker) ⊔ swiftBridge V t

abbrev gentleJoin (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  (gentlePiece a h).ker ⊔ gentleBridge V t

include o

theorem images :
    ((swiftStrict V t).comap (seam a h)).map (seam a h) = swiftJoin a h ∧
    ((gentleStrict V t).comap (seam a h)).map (seam a h) = gentleJoin a h := by
  rw [overlap,overlap,swift_old o,gentle_old o]
  exact ⟨rfl,rfl⟩

theorem intersections :
    (∃ f : CopiesOf K Marked.Label ≅ (swiftJoin a h).subscheme,
      ∀ i, inj K i ≫ f.hom ≫ (swiftJoin a h).subschemeι =
        OldNodes.fast V h.apart i ≫ seam a h) ∧
    (∃ f : CopiesOf K Bool ≅ (gentleJoin a h).subscheme,
      ∀ i, inj K i ≫ f.hom ≫ (gentleJoin a h).subschemeι =
        OldNodes.slow V h.apart i ≫ seam a h) := by
  have := seam_closed a h
  obtain ⟨⟨p,u⟩,⟨q,w⟩⟩ := OldNodes.schemes o
  obtain ⟨f,v⟩ := move (seam a h) p (images o).1
  obtain ⟨g,z⟩ := move (seam a h) q (images o).2
  refine ⟨⟨f,fun i => ?_⟩,⟨g,fun i => ?_⟩⟩
  · rw [v,← u i,Category.assoc,Category.assoc]
  rw [z,← w i,Category.assoc,Category.assoc]

end
end EPI.Incidence.Coble.SpecialUnion
