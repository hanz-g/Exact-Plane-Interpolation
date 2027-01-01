import EPIPaperICommonApplicationEllipticToOrdinaryImage
import EPIPaperILocalPoleReduction

/-! A single fixed slow extension works simultaneously for all selected fast tests -/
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



def SelectedPoles (X : Actual v fast f) (s : Bin K) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let u := EPI.Mixed.speed D m
    Prepared v D m B u →
    PoleTests X D s u.den u.num.toNat B.a.toNat B.b.toNat (fastNeed D B u).toNat)
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.poles_to_matches [CharZero K] (pr : Prime f)
    (N : A.G.rows) (r : A.G.cls N ≠ 0) (h : SelectedPoles A.X s) : A.fastMatches := by
  obtain ⟨ε,t,M,k,q⟩ := h
  refine ⟨ε,t,M,k,?_⟩
  intro D m w y c p
  exact ⟨N,r,image_of_dense pr _ (q D m w y c p).binary⟩

theorem select_poles
    (h : ∀ (D : Div) (B : Powers) (u : ℚ), FastData D B u →
       PoleTests X D s u.den u.num.toNat B.a.toNat B.b.toNat (fastNeed D B u).toNat) :
    SelectedPoles X s := by
  exact ⟨1,one_pos,1,one_pos,fun D _ _ _ c p => h D _ _ (p.fast_data c.placed)⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
