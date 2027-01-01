import EPIPaperICommonApplicationTransportConormal

/-! All sections are held on the original trait. The projection from the marked surface curve is fixed before choosing any of the markings. -/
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
open ActualSecondGeometry
open ModifiedCentre (gentleStrict)
open Thickness (baseMap diskMap SmoothingData)
open CurveEuler (curveMap)
open SpecialUnion (oldIdeal gentleJoin)
open SectionCurve (SamePair)
open EPI.ActualNormalConnecting (conormalBundle)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open scoped LaurentSeries
open EPI.Elliptic.MarkedCubic
variable {F : Type u} [Field F] [Algebra (LaurentSeries F) K]
  {Y₀ : Scheme.{u}} (M₀ : InvertibleSheaf Y₀) (π₀ : Y₀ ⟶ Spec (.of (PowerSeries F)))
local notation "ψ₀" => Spec.map (CommRingCat.ofHom (genericScalars F K))

structure MarkedRows.RelativePole (A : MarkedRows v f s)
    (M₀ : InvertibleSheaf Y₀) (π₀ : Y₀ ⟶ Spec (.of (PowerSeries F))) where
  q : A.G.ideal.subscheme ⟶ Y₀
  square : IsPullback q (A.G.ideal.subscheme ↘ Spec (.of K)) π₀ ψ₀
  iso : (AlgebraicGeometry.Scheme.Modules.pullback q).obj (M₀).obj ≅
    (conormalBundle A.G.cartier).obj
  z : Γ((M₀).obj,⊤)
  x : Γ(((M₀).objTensorPow 2).obj,⊤)
  y : Γ(((M₀).objTensorPow 3).obj,⊤)
  O : Spec (.of (PowerSeries F)) ⟶ Y₀
  overBase : O ≫ π₀ = 𝟙 _
  divisor : O.ker = (M₀).zeroIdealSheaf z
  nz : q.pullbackSections (M₀).obj ⊤ z ≠ 0
  hz : (ψ₀ ≫ O) (IsLocalRing.closedPoint K) ∉ (M₀).obj.nonvanishingLocus z
  hx : (ψ₀ ≫ O) (IsLocalRing.closedPoint K) ∈ ((M₀).objTensorPow 2).obj.nonvanishingLocus x
  hy : (ψ₀ ≫ O) (IsLocalRing.closedPoint K) ∈ ((M₀).objTensorPow 3).obj.nonvanishingLocus y
  δ : Fin 6 → PowerSeries F
  unit : IsUnit (δ 5)
  relation : PoleRelation M₀ z x y π₀ δ

variable {A M₀ π₀}
theorem MarkedRows.RelativePole.lift (p : A.RelativePole M₀ π₀) :
    ∃ Oη : SpecOf K ⟶ A.G.ideal.subscheme, Oη ≫ p.q = ψ₀ ≫ p.O ∧ Oη ≫ (A.G.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ := by
  have w : (ψ₀ ≫ p.O) ≫ π₀ = (𝟙 (SpecOf K)) ≫ ψ₀ := by
    rw [Category.assoc,p.overBase,Category.id_comp,Category.comp_id]
  exact ⟨p.square.lift _ _ w,p.square.lift_fst _ _ w,p.square.lift_snd _ _ w⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
