import EPIPaperILinkedMinimum

/-! The actual simultaneous conormal model supports every instance of the linked plane comparison. -/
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

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
variable {v : Ten → K × K} {f s : Bin K}
  {D T : Div} {a c q p : ℕ} {es ef ts : ℤ}

structure LinkedComparison (X : Actual v fast f) (Y : Actual v slow s) : Prop where
  bound : ∀ (D T : Div) (q p a c : ℕ) (ef es : ℤ),
    0 ≤ D.1 → 0 < q → 0 < p → 0 < a → 0 < c → TwoWeights.remainder D a c = T →
    fast.1 ≤ T.1 → slow.1 ≤ T.1 →
    SlowChoice Y D f q p a c (pair T slow) es → FastChoice X D T s q p a c ef →
    (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤ Target v T ef es (pair T slow) ∧
    (euler T - euler D = ef + es → pair T slow ≤ ef + es → ef + es ≤ pair T fast - 1 →
      (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)) →
      (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow)) →
      ExactOnDisk v D (max (q*a) (p*c)))

def LinkedModel (e : FieldOfDefinition →+* K) : Prop :=
  ∃ v f s P Z, ∃ h : LocalModel e v f s P Z,
    OnOneSurface v f s ∧ ConormalPair v f s ∧ AllDisks v f s ∧
    CentralComparison h.fast_smooth.actual h.smooth.actual ∧
    LinkedComparison h.fast_smooth.actual h.smooth.actual

theorem linked_model [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    LinkedModel e := by
  obtain ⟨v,f,s,P,Z,h,o,c,d,r⟩ := both_curves e
  exact ⟨v,f,s,P,Z,h,o,c,d,r,⟨fun _ _ _ _ _ _ _ _ =>
    proposition_three_two o d h.fast_smooth.actual h.smooth.actual h.fast_prime h.separate.1⟩⟩

theorem complex_linked : LinkedModel (Marked.embed ℂ) := linked_model _

end
end EPI.Incidence.Coble.SmoothingWithArcs
