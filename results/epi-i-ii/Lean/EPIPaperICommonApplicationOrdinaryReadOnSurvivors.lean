import EPIPaperICommonApplicationPlaneCoordinatesForSurvivors

/-! After fixing the small space, all points in one nonempty plane open allow the required jets -/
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

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}


theorem ordinary_embedding [CharZero K] [IsAlgClosed K]
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (j : W →ₗ[K] Coord f) (u : Function.Injective j)
    (pr : Prime f) (p : MarkedMeet.Crossing v f s O) :
    ∃ g : Forms K, res f g ≠ 0 ∧ ∀ Q : Fin 2 → K,
      (∀ l, Q ≠ markCoordinate (v l)) → eval Q f = 0 → eval Q g ≠ 0 →
      ∃ ρ : Coord f →ₐ[K] PowerSeries K, AtPoint ρ Q ∧ Function.Injective ρ ∧
        ρ (res f s) = PowerSeries.X + PowerSeries.C (eval Q s) ∧
        Function.Injective (initialJets (ρ.toLinearMap.comp j) (finrank K W)) := by
  obtain ⟨g,t,h⟩ := curve_open (fun _ : Unit => LinearMap.range j) pr p
  refine ⟨g,t,?_⟩
  intro Q a b d
  obtain ⟨ρ,m,k,c,l⟩ := h Q a b d
  refine ⟨ρ,m,k,c,?_⟩
  let r := (sectionJets ρ (finrank K W)).comp j
  have z := l () (finrank K W)
  rw [LinearMap.finrank_range_of_inj u,min_self,← LinearMap.range_comp] at z
  have i : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
    have v := r.finrank_range_add_finrank_ker
    change finrank K (LinearMap.range r) = finrank K W at z
    omega
  exact i

end
end EPI.Incidence.Coble.TwoWeights.Applications
