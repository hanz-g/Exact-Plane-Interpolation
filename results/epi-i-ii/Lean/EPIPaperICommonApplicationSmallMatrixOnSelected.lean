import EPIPaperICommonApplicationFastClassNotRepresentative

/-! No simultaneous choice: the fast class may depend on the small surviving space -/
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


theorem MarkedRows.find_small (N : A.G.rows) (p₀ : Prepared v D m P z) :
    ∃ U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)), U ≤ A.survivingOnFast N D P z ∧
      (finrank K U:ℤ) = min (finrank K (A.survivingOnFast N D P z):ℤ) (fastNeed D P z) ∧
      Module.Finite K U := by
  have := A.surviving_on_fast_finite (D:=D) (P:=P) (z:=z) N
  exact small_subspace _ _ p₀.ready.fast_rank.1.le

theorem MarkedRows.select_on_survivors (N : A.G.rows) (n : ¬ f ∣ s)
    (h : ∀ (D : Div) (P : Powers) (z : ℚ), FastData D P z →
      ∀ U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)), U ≤ A.survivingOnFast N D P z →
      (finrank K U:ℤ) = min (finrank K (A.survivingOnFast N D P z):ℤ) (fastNeed D P z) →
      Module.Finite K U → ∃ x : A.C.group, Function.Injective (A.fastMatrix x D P z U)) :
    A.selectedSmall N := by
  refine ⟨1,one_pos,1,one_pos,?_⟩
  intro D m _ _ c p₀
  obtain ⟨U,b,d,l⟩ := A.find_small N p₀
  have a₀ := p₀.ready.contact.left
  apply (A.small_fast_iff N n (by omega)).mpr
  exact ⟨U,b,d,h D _ _ (p₀.fast_data c.placed) U b d l⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
