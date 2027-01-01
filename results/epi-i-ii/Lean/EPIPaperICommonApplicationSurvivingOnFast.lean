import EPIPaperICommonApplicationSmallSubspace
import EPIPaperICommonApplicationEllipticToOrdinaryImage

/-! The subspace of the actual fast line cut out by one prescribed nonsplit slow row -/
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



abbrev MarkedRows.survivingOnFast (N : A.G.rows) (D : Div) (P : Powers) (z : ℚ) :
    Submodule K (OnFast A.C (EPI.Mixed.residual D P)) :=
  LinearMap.range ((along A.C (strict v (EPI.Mixed.residual D P))).domRestrict
    (A.S.pass N D (EPI.Mixed.residual D P) z.num.toNat z.den P.b.toNat P.a.toNat))

theorem MarkedRows.surviving_on_fast_finite (N : A.G.rows) :
    Module.Finite K (A.survivingOnFast N D P z) := by
  have : Module.Finite K Γ(strict v (EPI.Mixed.residual D P),⊤) :=
    Module.Finite.equiv (planeEquiv A.i _).symm
  exact Module.Finite.range _

abbrev MarkedRows.fastTopImage (R : A.C.rows) (D : Div) (P : Powers) (z : ℚ) :
    Submodule K (OnFast A.C (EPI.Mixed.residual D P)) :=
  (A.F.charts (A.C.cls R) D (EPI.Mixed.residual D P)).subspace R
    z.den z.num.toNat P.a.toNat P.b.toNat

abbrev MarkedRows.fastPrevious (R : A.C.rows) (D : Div) (P : Powers) (z : ℚ) : ℕ :=
  profileSize A.i A.C A.G D R z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1)

def MarkedRows.smallFastTest (N : A.G.rows) (D : Div) (P : Powers) (z : ℚ) : Prop :=
  let L := A.survivingOnFast N D P z
  ∃ U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)), U ≤ L ∧
    (finrank K U:ℤ) = min (finrank K L:ℤ) (fastNeed D P z) ∧
    ∃ R : A.C.rows, A.fastPrevious R D P z = 0 ∧ Disjoint U (A.fastTopImage R D P z)

theorem MarkedRows.small_fast_rank (N : A.G.rows) (h : A.smallFastTest N D P z) :
    ∃ R : A.C.rows, A.fastPrevious R D P z = 0 ∧
      FastTest A.F A.S R N D (EPI.Mixed.residual D P) z.den z.num.toNat P.a.toNat P.b.toNat
        (fastNeed D P z) := by
  obtain ⟨U,k,d,R,x,y⟩ := h
  have := A.surviving_on_fast_finite (D:=D) (P:=P) (z:=z) N
  refine ⟨R,x,?_⟩
  unfold FastTest
  dsimp only
  rw [LinearMap.range_comp]
  exact test_small_subspace _ _ U _ k d y

end
end EPI.Incidence.Coble.TwoWeights.Applications
