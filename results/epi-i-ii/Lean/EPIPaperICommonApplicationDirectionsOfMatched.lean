import EPIPaperICommonSymmetricMatchedToArrows
import EPIPaperICommonApplicationTestBySubline

/-! On the actual fast curve the moving line can be read off the fixed matched first-order evaluation -/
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

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.NativeMatchedPoleFirstOrder
variable (R : A.C.rows)

theorem MarkedRows.PointedFast.away_from_third [Infinite K] (n : eval Q s ≠ 0) :
    b.cut.comap (A.markAtThree^3).subschemeι = ⊤ := by
  let _ := Disk.curve_proper A.C
  have a : b.pole.x (IsLocalRing.closedPoint K) ∈ (A.markAtThree^3).support.compl := by
    rw [support_pow _ 3 (by decide)]
    exact b.off_trace n
  apply (comap_eq_top_iff _ _).mpr
  apply top_unique
  intro x _ m
  exact b.pole.contains a m ((A.markAtThree^3).range_subschemeι.subset ⟨x,rfl⟩)

theorem MarkedRows.PointedFast.directions_of_matched [Infinite K] (n : eval Q s ≠ 0) :
    let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K _ R.E
    ∀ (B : Submodule K Γ(R.E,⊤)) [Module.Finite K B], finrank K B = 4 →
    Function.Bijective (fun t : B => (b.pole.x.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
      (b.pole.x.ker^2).subschemeι.preimage_top.ge t.val) →
    (∀ t : Γ(R.E,⊤), t ∈ B ↔ projectedZero (A.markAtThree^3) R.p t) →
    ∀ {L : A.C.ideal.subscheme.Modules} {g : R.E ⟶ L} {l : Γ(L,⊤)}
      {y : Γ((conormalBundle A.C.cartier).obj ⊗ (A.markAtThree^3).sheaf,⊤)},
    MatchedPoleFirstOrderData K (conormalBundle A.C.cartier) R (A.markAtThree^3) b.pole.x L g l y →
    saturatedSections (R.E ⊗ b.cut.sheaf) → b.directions R := by
  intro _ B _ c u a L g l y t r
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  have p := matched_to_arrows (M:=conormalBundle A.C.cartier) b.cartier R (A.markAtThree^3)
    b.pole.x (by rw [pow_one]; exact b.pole.cut) b.germ.centre_mem
    (b.away_from_third n) B c u a t r
  exact directions_of_two (M:=conormalBundle A.C.cartier) b.germ b.cartier b.pole _ R.i R.p p

end
end EPI.Incidence.Coble.TwoWeights.Applications
