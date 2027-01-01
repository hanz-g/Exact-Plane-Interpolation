import EPIEllipticMarkedCubicGeometricMark
import EPIPaperICommonApplicationBridgeToTests

/-! A geometric criterion for the two slow tests, with no prescribed change of variables. The two old coordinates use the orientation from the ordered contacts. -/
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

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type u} [Field F] [CharZero F] {S : Type u} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open EPI.Elliptic.MarkedCubic
variable [IsAlgClosed F] [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]
open TauCeti
variable [Algebra K S]
open WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R]
local notation "inc" => includePS F
local notation "emb" => algebraMap (LaurentSeries F) S

theorem MarkedRows.single_of_old {c : A.ThreeLines D} (d : c.Simple)
    {δ : Fin 6 → PowerSeries F} (l : IsUnit (δ 5))
    {B : RawContacts δ R} (p : OldRuling B)
    (m : c.PrimitiveModel S (EPI.Mixed.numbers D).x.toNat (emb ∘ inc ∘ δ))
    (σ : Fin 9 → Fin 9) (b : Fld →+* F) {z y : F}
    (u : z ≠ 0) (v' : y ≠ 0) (P : p.Section z m.xP m.yP) (Q : p.Marked y m.other)
    (a : z / p.origin = b (EPI.Elliptic.w ^ (-2:ℤ)) ^ 2)
    (r : p.origin / y = b (EPI.Elliptic.scalar D 0 σ)) :
    A.ByLabel D σ := by
  obtain ⟨h,⟨t⟩⟩ := B.normalize l
  have hP := p.point_of_section l u P
  have hQ := p.mark_of_section l v' Q
  rw [a] at hP
  have e : y / p.origin = (b (EPI.Elliptic.scalar D 0 σ))⁻¹ := by rw [← r,inv_div]
  rw [e] at hQ
  exact A.single_of_bridge d δ (B.axes l) l.unit_spec h t m σ b hP hQ

end
end EPI.Incidence.Coble.TwoWeights.Applications
