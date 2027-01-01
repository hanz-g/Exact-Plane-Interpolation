import EPIPaperICommonApplicationOrdinaryActualParameter

/-! Choose Q outside any prescribed proper closed set and a finite set of levels, after fixing U -/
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


theorem MarkedRows.select_ordinary [CharZero K] [IsAlgClosed K] [Infinite K]
    [FiniteDimensional K U] (k : U ≤ A.survivingOnFast N D P z)
    (n : ¬ f ∣ s) (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    (g : Bin K) (ng : res f g ≠ 0) (T : Finset K) :
    ∃ (j : U →ₗ[K] Coord f), Function.Injective j ∧
      A.readsSurvivors (EPI.Mixed.residual D P) U j ∧
      ∃ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) ∧ Q ≠ O ∧
        eval Q f = 0 ∧ eval Q s ≠ 0 ∧ eval Q g ≠ 0 ∧ eval Q s ∉ T ∧
        ∃ b : A.PointedFast Q, b.germ.HasParameter ∧
          Function.Injective (initialJets (b.ρ.toLinearMap.comp j) (finrank K U)) := by
  classical
  obtain ⟨j,r,w⟩ := A.embed_survivors U N k n
  obtain ⟨h,a,l⟩ := A.ordinary_poles U j r pr p
  have ne : res f (g*h) ≠ 0 := by
    let _ := coord_domain pr
    rw [map_mul]
    exact mul_ne_zero ng a
  obtain ⟨Q,x,y,b,d,z₀⟩ := EPI.MovingZero.avoids pr p (insert 0 T) ne
  rw [map_mul,mul_ne_zero_iff] at y
  rw [Finset.mem_insert,not_or] at z₀
  obtain ⟨q,e⟩ := l Q b x y.2
  exact ⟨j,r,w,Q,b,d,x,z₀.1,y.1,z₀.2,q,q.uniform,e⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
