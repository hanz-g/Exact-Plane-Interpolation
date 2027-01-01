import EPIPaperICommonApplicationSmallPoleAtQ

/-! Only one subspace of the surviving system is needed for each selected divisor -/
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


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}


def MarkedRows.smallPoleTest (N : A.G.rows) (D : Div) (P : Powers) (z : ℚ) : Prop :=
  let L := A.survivingOnFast N D P z
  ∃ U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)), U ≤ L ∧
    (finrank K U:ℤ) = min (finrank K L:ℤ) (fastNeed D P z) ∧ A.smallPole U z

def MarkedRows.selectedSmallPoles (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.smallPoleTest N D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.small_poles_suffice [CharZero K] (N : A.G.rows) (n : ¬ f ∣ s)
    (h : A.selectedSmallPoles N) : A.selectedSmall N := by
  obtain ⟨ε,t,M,k,b⟩ := h
  refine ⟨ε,t,M,k,?_⟩
  intro D m u y c p₀
  have a₀ := p₀.ready.contact.left
  obtain ⟨U,s,d,o⟩ := b D m u y c p₀
  have := A.surviving_on_fast_finite (D:=D) (P:=EPI.Mixed.select D m) (z:=EPI.Mixed.speed D m) N
  have := Submodule.finiteDimensional_of_le s
  exact (A.small_fast_iff N n (by omega)).mpr ⟨U,s,d,A.small_pole_class U o⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
