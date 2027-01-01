import EPIPaperICommonApplicationOrdinaryImage

/-! One Taylor branch, taken after the slow extension, replaces a family indexed by all prescribed subspaces. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {g : C.group → Coker v fast} {l : G.group → Coker v slow}
    (F : Readings i C G X s g) (S : Readings i G C Y f l)
    (R : C.rows) (N : G.rows)
open EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image
variable {T : Div} {q p a c e : ℕ}

open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) (b : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)

def LocalPair (X : Actual v fast f) (Y : Actual v slow s) (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ t : TestRow slow → K, SlowJets Y D f P z t ∧
    AtImage X D (EPI.Mixed.residual D P) s
      (output Y D f t z.num.toNat z.den P.b.toNat P.a.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat

def SheetPole (X : Actual v fast f) (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ N : G.rows, TwoSheets i C N D P.b.toNat ∧
    AtImage X D (EPI.Mixed.residual D P) s
      (output Y D f (S.row (G.cls N)) z.num.toNat z.den P.b.toNat P.a.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat

omit [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))] in
theorem sheet_of_poles [CharZero K] (r : Prime f)
    (t : ∃ N : G.rows, TwoSheets i C N D P.b.toNat)
    (h : PoleTests X D s z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat) :
    SheetPole S X D P z := by
  obtain ⟨N,k⟩ := t
  exact ⟨N,k,image_of_dense r _ h.binary⟩

include u b in
theorem local_pair (p : Prepared v D m P z) (h : FullInterval D m)
    (k : SheetPole S X D P z) : LocalPair X Y D P z := by
  obtain ⟨N,t,j⟩ := k
  exact ⟨_,read_jets S N (sheets_suffice N u b p h t),j⟩


end
end EPI.Incidence.Coble.TwoWeights.Applications
