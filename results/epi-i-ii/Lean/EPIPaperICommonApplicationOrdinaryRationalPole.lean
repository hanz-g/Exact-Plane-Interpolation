import EPIPaperICommonApplicationPoleOnStrictCurve

/-! Use the ideal of the actual closed point of the lifted disk -/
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

variable {A} {Q : Fin 2 → K} (b : A.PointedFast Q)


abbrev MarkedRows.PointedFast.cut : A.C.ideal.subscheme.IdealSheafData :=
  (centre K ≫ b.arc.g).ker

def MarkedRows.PointedFast.germ : AtTrace (K:=K) b.cut K :=
  ⟨b.arc.g,b.arc.base,b.arc.dense,le_rfl⟩

theorem MarkedRows.PointedFast.over :
    (centre K ≫ b.arc.g) ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ := by
  rw [Category.assoc,b.arc.base,Branch.centre,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have t : PowerSeries.constantCoeff.comp (algebraMap K (PowerSeries K)) = RingHom.id K :=
    RingHom.ext (fun x => PowerSeries.constantCoeff_C x)
  rw [t]
  exact Spec.map_id (.of K)

def MarkedRows.PointedFast.pole : RationalSection K b.cut :=
  ⟨centre K ≫ b.arc.g,b.over,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
