import EPIPaperISeamEnds

/-! Realize both simple circuits by the actual points of the seam, using the old divisor and the local ruling test for incidence. -/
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

def Joins (o : Old a h) (x : Swift a h) (A B : Vertex) : Prop :=
  ∃ i j, OldAt x i ∧ SheetAt o x j ∧
    ((A = .inl i ∧ B = .inr j) ∨ (B = .inl i ∧ A = .inr j))

include o

theorem join_iff (l : LabelFrame.Atlas V) (p : SpecialNode.Nodes e (SpecialNode.fast V))
    (A B : Vertex) :
    Joins o (fastEquiv o p) A B ↔ SpecialNode.fastJoins V p A B := by
  simp only [Joins,old_test o,sheet_test o l,SpecialNode.fastJoins,FastContacts.joins]
  simp

theorem circuits (l : LabelFrame.Atlas V) :
    ∃ u : Fin 16 → Swift a h, ∃ w : Fin 6 → Swift a h,
      Function.Bijective (Sum.elim u w) ∧
      (∀ i, Joins o (u i) (longVertices i) (longVertices (i+1))) ∧
      (∀ i, Joins o (w i) (shortVertices i) (shortVertices (i+1))) ∧
      Function.Injective longVertices ∧ Function.Injective shortVertices ∧
      (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) ∧
      longVertices 0 = lineV ∧ shortVertices 0 = lineV ∧
      (∀ x, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x) := by
  obtain ⟨L,S,b,g,r,rest⟩ := SpecialNode.fast_loops V
  refine ⟨fastEquiv o ∘ L,fastEquiv o ∘ S,?_,fun i => (join_iff o l _ _ _).mpr (g i),
    fun i => (join_iff o l _ _ _).mpr (r i),rest⟩
  have w : Sum.elim (fastEquiv o ∘ L) (fastEquiv o ∘ S) = fastEquiv o ∘ Sum.elim L S :=
    funext fun i => by cases i <;> rfl
  rw [w]
  exact (fastEquiv o).bijective.comp b

def GentleJoins (x : Gentle a h) (A B : Bool) : Prop :=
  (center V).subschemeι x.val ∈ (ExceptionalWeight.point (specialList e) 0).support ∧
    ((A = false ∧ B = true) ∨ (B = false ∧ A = true))

theorem oval :
    ∃ L : Fin 2 → Gentle a h, Function.Bijective L ∧
      (∀ i, GentleJoins (L i) (SpecialNode.oval i) (SpecialNode.oval (i+1))) ∧
      Function.Bijective SpecialNode.oval ∧
      (∀ i, (L i).val = slow V h.apart (SpecialNode.oval i) (star K)) := by
  obtain ⟨w,b,j,r,z⟩ := SpecialNode.slow_loop V
  refine ⟨slowEquiv o ∘ w,(slowEquiv o).bijective.comp b,fun i => ⟨?_,j i⟩,r,?_⟩
  · have k := congrArg Scheme.IdealSheafData.support o.seam_ideals.2
    nth_rw 2 [support_comap] at k
    exact k.le (slowEquiv o (w i)).property
  intro i
  rw [← z i]
  rfl

end
end EPI.Incidence.Coble.OldNodes
