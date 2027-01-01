import EPIPaperICommonApplicationOnlyOneImage
import EPIPaperILocalPoleReduction
/-! A single comparison of actual sections suffices for the central slow jet test. -/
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

def SlowJets (Y : Actual v slow s) (D : Div) (f : Bin K) (P : Powers) (z : ℚ)
    (l : TestRow slow → K) : Prop :=
  finrank K (space Y D f l z.num.toNat z.den P.b.toNat P.a.toNat (P.b.toNat-1)) = 0 ∧
  (finrank K (space Y D f l z.num.toNat z.den P.b.toNat P.a.toNat P.b.toNat) : ℤ) ≤
    pair (EPI.Mixed.residual D P) slow - slowNeed D P z

theorem read_jets [IsIntegral G.ideal.subscheme] (b : Slow i C N D P z) :
    SlowJets Y D f P z (S.row (G.cls N)) := by
  have u := S.bound N D z.num.toNat z.den P.b.toNat P.a.toNat
  exact ⟨Nat.eq_zero_of_le_zero ((u _).trans_eq b.1),(Int.ofNat_le.mpr (u _)).trans_eq b.2⟩

def surviving (v : Ten → K × K) (T : Div) (f : Bin K) {s : Bin K}
    (B : Submodule K (Coord s)) : Submodule K (Coord f) :=
  LinearMap.range ((restrictTo v f T).domRestrict (B.comap (restrictTo v s T)))

theorem surviving_finite (B : Submodule K (Coord s)) :
    FiniteDimensional K (surviving v T f B) :=
  Module.Finite.range _


end
end EPI.Incidence.Coble.TwoWeights.Applications
