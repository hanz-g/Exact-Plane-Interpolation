import EPIPaperICommonApplicationPlaneRelationAtThePole

/-! One fixed upper bound on pole sections before choosing the binary direction -/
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
variable {A : MarkedRows v f s}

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

variable {Q : Fin 2 → K} (b : A.PointedFast Q)


def MarkedRows.PointedFast.poleData (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  ∃ (γ : PowerSeries K) (Z : PolySpace K), IsUnit γ ∧ FiniteDimensional K Z ∧
    finrank K Z + d ≤ P.a.toNat ∧
    EPI.MovingZero.Binary.divide Z (Polynomial.C PowerSeries.X) = ⊥ ∧
    ∀ᶠ y in cofinite, ∃ (r : PowerSeries K) (S : PolySpace K),
      PowerSeries.constantCoeff r = y ∧ FiniteDimensional K S ∧
      EPI.MovingZero.Binary.divide S (Polynomial.X - Polynomial.C r) ≤ Z ∧
      ∀ᶠ t in cofinite, b.readsPlane D P z γ r S t

theorem MarkedRows.PointedFast.small_pole
    (k : U ≤ A.survivingOnFast N D P z) (q₀ : eval Q s ≠ 0)
    {j : U →ₗ[K] Coord f} (w : A.readsSurvivors (EPI.Mixed.residual D P) U j)
    (m₀ : Function.Injective (initialJets (b.ρ.toLinearMap.comp j) (finrank K U)))
    (h : b.poleData D P z (finrank K U)) : A.smallPole U z := by
  obtain ⟨γ,Z,l,v,g,a₀,f₀⟩ := h
  refine ⟨b.sample U j γ,Z,v,g,a₀,b.sample_injective U q₀ j l m₀,?_⟩
  filter_upwards [f₀] with y z₀
  obtain ⟨r,S,e,i,m₁,p₀⟩ := z₀
  refine ⟨r,S,e,i,m₁,?_⟩
  filter_upwards [p₀] with t d
  exact b.lifts_kernel U N k w d

end
end EPI.Incidence.Coble.TwoWeights.Applications
