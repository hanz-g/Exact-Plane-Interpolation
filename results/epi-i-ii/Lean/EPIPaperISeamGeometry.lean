import EPIPaperISeamCircuits

/-! One common marked disk realizes the disjoint reduced cuts and both sets of circuits, with old components and locally read ruling labels. -/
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

open EPI.Incidence.Coble.FiberEquation (Over)

structure Marking (o : Old a h) : Prop where
  split : (∃ f : CopiesOf K Marked.Label ≅ ((swiftStrict V t).comap (seam a h)).subscheme,
       ∀ i, inj K i ≫ f.hom ≫ ((swiftStrict V t).comap (seam a h)).subschemeι = fast V h.apart i) ∧
    (∃ f : CopiesOf K Bool ≅ ((gentleStrict V t).comap (seam a h)).subscheme,
       ∀ i, inj K i ≫ f.hom ≫ ((gentleStrict V t).comap (seam a h)).subschemeι = slow V h.apart i)
  count : Nat.card (Swift a h) = 22 ∧ Nat.card (Gentle a h) = 2
  disjoint : Disjoint ((swiftStrict V t).comap (seam a h)).support
      ((gentleStrict V t).comap (seam a h)).support
  unique : ∀ x, (∃! i, OldAt (a:=a) (h:=h) x i) ∧ ∃! j, SheetAt o x j
  fast : ∃ u : Fin 16 → Swift a h, ∃ w : Fin 6 → Swift a h,
      Function.Bijective (Sum.elim u w) ∧
      (∀ i, Joins o (u i) (longVertices i) (longVertices (i+1))) ∧
      (∀ i, Joins o (w i) (shortVertices i) (shortVertices (i+1))) ∧
      Function.Injective longVertices ∧ Function.Injective shortVertices ∧
      (∀ i j, longVertices i = shortVertices j ↔ i = 0 ∧ j = 0) ∧
      longVertices 0 = lineV ∧ shortVertices 0 = lineV ∧
      (∀ x, (∃ i, longVertices i = x) ∨ ∃ i, shortVertices i = x)
  slow : ∃ L : Fin 2 → Gentle a h, Function.Bijective L ∧
      (∀ i, GentleJoins (L i) (SpecialNode.oval i) (SpecialNode.oval (i+1))) ∧
      Function.Bijective SpecialNode.oval ∧
      (∀ i, (L i).val = slow V h.apart (SpecialNode.oval i) (star K))

include o in
theorem marking (l : LabelFrame.Atlas V) : Marking o :=
  ⟨schemes o, card o, mutually_disjoint o, ends o l, circuits o l, oval o⟩

open EPI.Incidence.Coble.CenterMeet

theorem geometric (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ CurveField.Rational V ∧
        ∃ (a : FiberEquation.Complete V W) (t : BlowBase.central e ⟶ BlowCenter.Surface W)
          (h : Over W PowerSeries.constantCoeff (specialList e) t),
          ModifiedFamily.Simultaneous a h ∧ (∀ x, ModifiedCentre.At V t x) ∧
          ∃ o : Old a h, Marking o := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,_,_,d,z,o,_⟩ :=
    ModifiedCentre.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,b,m,r,a,t,h,d,z,o,marking o l⟩

end
end EPI.Incidence.Coble.OldNodes
