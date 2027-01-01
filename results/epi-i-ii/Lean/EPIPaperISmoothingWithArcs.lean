import EPI.SeamCurveFieldResult
import EPIPaperIConcreteLinkedArcs

/-! The marked smoothing and the second deformation with two prescribed
contact orders. The same central curves, geometric markings, and four-point
frame are used for all multiplicity vectors and all degrees. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

def SpecializesAll (v : Ten → K × K) (b : Ten → PowerSeries K × PowerSeries K) : Prop :=
  ∀ D : Div,
    extending D b ≤ sections v D ∧
    finrank K (extending D b) = planeDim (ordersOf D) (reduceMarks (inc K) b) (D.1.toNat+1) ∧
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (extending D b) ∧
    ∀ g, g ∈ extending D b ↔ ∃ z : CoeffCol D → PowerSeries K,
      Smoothing.tests D b (Seam.unpack z) = 0 ∧
      MvPolynomial.map PowerSeries.constantCoeff (Seam.unpack z) = g

theorem specializes_all {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
    (h : reduceMarks PowerSeries.constantCoeff b = v) : SpecializesAll v b := by
  subst v
  exact fun D => ⟨extending_special D b,extending_dimension D b,extending_lower D b,
    extending_iff⟩

open TwoWeights

def LinkedAll (v : Ten → K × K) (f s : R K) (W : Germ.Variables → PowerSeries K)
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) : Prop :=
  fibre K (Germ.fastOf W) = f ∧ fibre K (Germ.slowOf W) = s ∧
  truncated fast (Germ.marksOf W) (q-1) (Germ.fastOf W) ∧
  truncated slow (Germ.marksOf W) (p-1) (Germ.slowOf W) ∧
  ∀ (D : Div) (a c : ℕ), 0 ≤ D.1 → 0 < a → 0 < c →
    predecessorTests D W q p a c →
      genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (linkedSpace D v W a c hq hp)

def OnOneSurface (v : Ten → K × K) (f s : R K) : Prop :=
  Coble.pair fast slow = 1 ∧
  (arithmeticGenus fast,Coble.norm fast,Kdot fast) = (2,-9,11) ∧
  (arithmeticGenus slow,Coble.norm slow,Kdot slow) = (1,-1,1) ∧
  finrank K (Coker v fast) = 10 ∧ finrank K (Coker v slow) = 1 ∧
  ∀ τ : Fin 4 ↪ Ten, ∃ (H : Germ.Chart) (k : Ten × Fin 2) (S : Columns K),
    H.four = τ ∧ Adapted v f s H k S ∧
    ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (F : Coker v fast) (G : Coker v slow),
      ∃! W, ContactOrders v f s H k S q p F G W ∧
        SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp

theorem on_smoothing {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {T : FastContacts.Family e v f}
    (h : LocalModel e v f s P T) :
    OnOneSurface v f s := by
  obtain ⟨a,m,n⟩ := FastCurve.numbers
  refine ⟨a,m,n,h.rigid.2.2.2.1,h.rigid.2.2.2.2,?_⟩
  intro τ
  obtain ⟨H,k,S,r,hS⟩ := h.charts τ
  refine ⟨H,k,S,r,hS,?_⟩
  intro q p hq hp F G
  obtain ⟨W,w,u⟩ := hS.two_orders hq hp F G
  refine ⟨W,⟨w,specializes_all w.2.1.1,?_⟩,fun W' h' => u W' h'.1⟩
  obtain ⟨x,y,z,r⟩ := specialize_equations hS w
  refine ⟨x,y,⟨fstEq W,rfl,?_⟩,⟨sndEq W,rfl,?_⟩,?_⟩
  · rwa [Nat.sub_add_cancel hq]
  · rwa [Nat.sub_add_cancel hp]
  intro D a c d ha hc hs
  exact on_arc hS w h.fast_smooth.actual h.smooth.actual h.fast_prime h.separate.1 hq hp d ha hc hs

theorem geometric_with_arcs [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      OnOneSurface v f s ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ FiberEquation.Complete V W ∧
        Rational V ∧ (∀ (r : Resolution V) (Q : Quartics (Marked.point e)), Compatible V r Q) ∧
        IntegralFiber.IntegralPair v f s ∧ IsIntegral (FiberEquation.center V).subscheme ∧
        One v 67 f 6 s P ∧ Pair (μ:=μ) (Y:=T) v f s V W ∧ SmoothOfRelativeDimension 1 (centerMap V) ∧ IsProper (centerMap V) := by
  obtain ⟨v,f,s,P,T,h,t⟩ := CurveField.geometric e
  exact ⟨v,f,s,P,T,h,on_smoothing h,t⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
