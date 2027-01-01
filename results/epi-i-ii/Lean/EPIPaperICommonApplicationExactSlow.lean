import EPIPaperICommonApplicationRange

/-! The two elliptic dimensions are exactly the two entries appearing in the comparison. -/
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

def Slow (i : Function.Injective v) (C : Realized K (strict v fast))
    (N : G.rows) (D : Div) (P : Powers) (z : ℚ) : Prop :=
  profileSize i G C D N z.num.toNat z.den P.b.toNat P.a.toNat (P.b.toNat-1) = 0 ∧
    (profileSize i G C D N z.num.toNat z.den P.b.toNat P.a.toNat P.b.toNat : ℤ) =
    pair (EPI.Mixed.residual D P) slow - slowNeed D P z

theorem read_slow (r : Ready v D P z) (c : (P.b : ℝ) ≤ 0.095*m)
    (b : EllipticConclusion i N D C P.a P.b.toNat z) : Slow i C N D P z := by
  have e (n : ℕ) : profileSize i G C D N z.num.toNat z.den P.b.toNat P.a.toNat n =
      finrank K (slowSections i N D C P.a P.b.toNat z n) :=
    by rw [← same_weights (D:=D) (C:=C) i N (weights r.contact) n]
  rw [Slow,e,e,b.predecessor,b.dimension,(slow_interval r c).2]
  simp


end
end EPI.Incidence.Coble.TwoWeights.Applications
