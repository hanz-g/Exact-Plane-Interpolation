import EPIPaperICommonApplicationSelectOrdinarySurvivors

/-! A relation on the fast curve is read in the plane without making any choices of lifts -/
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


theorem MarkedRows.read_relation (k : U ≤ A.survivingOnFast N D P z)
    {j : U →ₗ[K] Coord f} (r : A.readsSurvivors (EPI.Mixed.residual D P) U j)
    (x : A.C.group) (u : U) :
    (A.fastChart x D P).residual.read u.val = (A.fastChart x D P).chart.φ (j u) := by
  obtain ⟨l,w⟩ := A.lift_surviving U N k
  rw [r u (l u) (w u).1,← (w u).1]
  exact (A.fastChart x D P).compare (l u)

abbrev MarkedRows.fastW (x : A.C.group) (D : Div) (P : Powers) (z : ℚ) :=
  Wspace A.C (A.fastChart x D P).model A.G.ideal (markedLine (separate A.i) D)
    z.den z.num.toNat P.a.toNat P.b.toNat P.a.toNat

theorem MarkedRows.kernel_on_plane (k : U ≤ A.survivingOnFast N D P z)
    {j : U →ₗ[K] Coord f} (r : A.readsSurvivors (EPI.Mixed.residual D P) U j)
    (x : A.C.group) (w : A.fastW x D P z) (u : U) :
    A.fastMatrix x D P z U (w,u) = 0 ↔
      lastRead A.C (A.fastChart x D P).chart z.den z.num.toNat P.a.toNat P.b.toNat w =
        (A.fastChart x D P).chart.φ (res f s ^ P.b.toNat * j u) := by
  let E := A.fastChart x D P
  change lastRead _ E.chart _ _ _ _ w + -(E.chart.φ (res f s)^P.b.toNat *
    E.residual.read u.val) = 0 ↔ _
  rw [← sub_eq_add_neg,sub_eq_zero,A.read_relation U N k r,map_mul,map_pow]

end
end EPI.Incidence.Coble.TwoWeights.Applications
