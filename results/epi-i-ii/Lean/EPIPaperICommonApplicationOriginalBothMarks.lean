import EPIPaperIScalarOriginalBothMarks
import EPIEllipticMarkedCubicPoleSpecialSeparation
import EPIPaperICommonApplicationOldJets

/-! From two marked sections on the original trait to the common single model. The trace is separated from the pole by the period itself. -/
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
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type u} [Field F] [CharZero F] {S : Type u} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open EPI.Elliptic.MarkedCubic
variable [IsAlgClosed F] [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]
open TauCeti
variable [Algebra K S]
open WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R]
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.CobleOppositeRuling
open Lift
variable [Algebra (LaurentSeries F) K] [Algebra.IsAlgebraic (LaurentSeries F) K]
    [IsAlgClosed K] {Y₀ : Scheme.{u}} {δ : Fin 6 → PowerSeries F}
    {u x y : R} {p : OldJets (K := F) u x y} (r : p.Chart δ)
    (q : A.G.ideal.subscheme ⟶ Y₀) (M₀ : InvertibleSheaf Y₀)
    (Z : Γ(M₀.obj,⊤)) (H : Γ((M₀.objTensorPow 2).obj,⊤)) (B : Γ((M₀.objTensorPow 3).obj,⊤))
    (π : Y₀ ⟶ Spec (.of (PowerSeries F)))
    (j₀ : (AlgebraicGeometry.Scheme.Modules.pullback q).obj M₀.obj ≅
      (conormalBundle A.G.cartier).obj)
    (O : SpecOf K ⟶ A.G.ideal.subscheme)
    (base : O ≫ (A.G.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _)
    (P₀ : RationalSection K (traceIdeal A.G A.C.ideal)) {J : A.G.ideal.subscheme.IdealSheafData}
    (Q₀ : RationalSection K J)
    {τ : Γ((scalarLine A.traceLine (conormalBundle A.G.cartier) (A.twistSlow D)
      ((EPI.Mixed.numbers D).x.toNat+1) 1).obj,⊤)}
local notation "o" => (O ≫ q) (IsLocalRing.closedPoint K)

include j₀ base in
theorem MarkedRows.single_of_original_marks
    (pos : Nonnegative D) (nx : 0 ≤ (EPI.Mixed.numbers D).x)
    {c : A.ThreeLines D} (d : c.Simple) (l : IsUnit (δ 5))
    (b : Fld →+* F) {U V : BinaryForm F 1} {ξ η : F}
    (h : linearValue U ξ 1 = 0) (k : linearValue V η 1 = 0)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endTerm p.X) (endpoint U))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint V) (endTerm p.X))
    (str : q ≫ π = (A.G.ideal.subscheme ↘ Spec (.of K)) ≫
      Spec.map (CommRingCat.ofHom (genericScalars F K)))
    (hz : o ∉ M₀.obj.nonvanishingLocus Z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus H)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus B)
    (nu : q.pullbackSections M₀.obj ⊤ Z ≠ 0)
    (eq : PoleRelation M₀ Z H B π δ)
    (sP : OldSpecialization q r.ruling (poleNet M₀ Z H B) P₀ ξ)
    (sQ : OldSpecialization q r.ruling (poleNet M₀ Z H B) Q₀ η)
    (nt : τ ≠ 0)
    (zero : Q₀.x (IsLocalRing.closedPoint K) ∉
      (scalarLine A.traceLine (conormalBundle A.G.cartier) (A.twistSlow D)
        ((EPI.Mixed.numbers D).x.toNat+1) 1).obj.nonvanishingLocus τ) :
    A.ByLabel D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have t := A.trace_degrees
  have hL := A.twist_degree pos
  have hl : (A.twistSlow D).eulerDegree K = -((EPI.Mixed.numbers D).x.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nx,hL]
  obtain ⟨nz,sep,_⟩ := p.pole_separated b h poles
  have hV (i : Bool) := (other.nonzero i).mpr (p.horizontal i)
  have nz' : η ≠ 0 := (root_of_linear k (hV true)).symm ▸ root_nonzero hV
  obtain ⟨m,s₁,s₂⟩ := c.original_marked q M₀ Z H B r.ruling P₀ Q₀ A.genusS t.2 t.1 hl
    j₀ O base π l nz sep nz' str hz ha hd nu eq sP sQ nt zero
  exact A.single_of_old_jets d l r m b h k s₁ s₂ poles other

end
end EPI.Incidence.Coble.TwoWeights.Applications
