import EPIPaperICommonApplicationOrdinaryReadOnSurvivors

/-! Lift the very same ordinary point to the original fast curve, retaining its formal parameter -/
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


structure MarkedRows.PointedFast (Q : Fin 2 → K) where
  ρ : Coord f →ₐ[K] PowerSeries K
  atQ : AtPoint ρ Q
  inj : Function.Injective ρ
  parameter : ρ (res f s) = PowerSeries.X + PowerSeries.C (eval Q s)
  arc : AtTrace (K:=K) (⊥ : A.C.ideal.subscheme.IdealSheafData) K
  plane : arc.g ≫ A.C.ideal.subschemeι ≫ BlowCenter.down (coordsOf v) = Branch.plane ρ
  special : centre K ≫ (arc.g ≫ A.C.ideal.subschemeι ≫ BlowCenter.down (coordsOf v)) =
    Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ markedPoint Q

theorem MarkedRows.ordinary_poles [CharZero K] [IsAlgClosed K] [Infinite K]
    [FiniteDimensional K U] (j : U →ₗ[K] Coord f) (u : Function.Injective j)
    (pr : Prime f) (p : MarkedMeet.Crossing v f s O) :
    ∃ g : Forms K, res f g ≠ 0 ∧ ∀ Q : Fin 2 → K,
      (∀ l, Q ≠ markCoordinate (v l)) → eval Q f = 0 → eval Q g ≠ 0 →
      ∃ b : A.PointedFast Q,
        Function.Injective (initialJets (b.ρ.toLinearMap.comp j) (finrank K U)) := by
  obtain ⟨g,t,h⟩ := ordinary_embedding j u pr p
  refine ⟨g,t,?_⟩
  intro Q a b d
  obtain ⟨ρ,m,k,c,l⟩ := h Q a b d
  let _ := A.integralF
  obtain ⟨r,i,z,e,w⟩ := actual_original_ordinary_formal_curve_point A.i a m k A.X A.curveF
  exact ⟨⟨ρ,m,k,c,⟨r,e,z,bot_le⟩,i,w⟩,l⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
