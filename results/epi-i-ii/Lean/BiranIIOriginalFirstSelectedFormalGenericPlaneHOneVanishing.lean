import BiranIINativePolynomialProjectiveScalarPositiveTwist
import BiranIIOriginalFirstSelectedFormalGenericIso
import BiranIINativeSchemeIsoPullbackCohomology
import BiranIIOriginalFirstSelectedFormalGenericPlaneHigherVanishing
import EPISharedNativeOriginalSignedPlaneHOneZero

/-! The original chosen first formal generic base T is identified with
the actual coefficient-extended polynomial plane, with both original
projections. Here the original base and D₀ are literal Fin3 polynomial
Proj and its degree-n twisting sheaf, not arbitrary Y or an assumed
line isomorphism. Actual H¹ zero follows along the very same scalar Cartesian map and
native scheme-iso pullback, using the actual signed plane H¹ theorem
on the coefficient field. No generic H⁰, proper-flat Euler or arbitrary
base extension proof is asserted. -/
namespace BiranII.OriginalFirstSelectedFormalGenericPlaneHOneVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstSelectedFormalGenericIso
open BiranII.NativeSchemeIsoPullbackCohomology BiranII.NativePolynomialProjectiveScalarTwist
open EPI.ActualPolynomialProjectiveBaseChange
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k]
local notation "PG" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "Yplane" => (Proj PG)
local notation "πplane" => (Proj.toSpecCoeff (R := k) PG)

local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
def OriginalPlaneGenericHOneZero {X : Scheme.{u}} (M : X.Modules) : Prop :=
  Subsingleton (Cohomology M 1)

theorem actual_original_first_selected_formal_generic_fin3_positive_HOne_zero
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Yplane))
    (hbase : ∀ i, p i ≫ πplane = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Yplane) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ πplane = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback πplane (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
      (π := πplane) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {R : Type u} [CommRing R] [Algebra k R]
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    (n : ℕ) :
    let _X₀ := pullback (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let pX := pullback.snd (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
    let pZ := (pullback.fst pE g ≫ pullback.fst pX E.ι) ≫ pullback.fst (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let toY : T ⟶ Yplane := pZ ≫ ((originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst πplane (originalParameterProjection k))
    let D₀ : (Proj PG).Modules := Proj.twistingSheaf PG (n : ℤ)
    let Qη := (Scheme.Modules.pullback toY).obj D₀
    OriginalPlaneGenericHOneZero Qη := by
  intro X₀ pX X' pE g T pZ toY D₀ Qη
  change Subsingleton (Cohomology Qη 1)
  obtain ⟨e,hL,hY,_hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := πplane) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  let gfrac := MvPolynomial.homogeneousSubmodule (Fin 3) L
  let Pfrac := Proj gfrac
  let fscalar := nativePolynomialProjectiveScalarProjection (Fin 3) k L
  let piFrac := Proj.toSpecCoeff (R := L) gfrac
  have Hs := actual_native_polynomial_projective_scalar_cartesian (Fin 3) k L
  let eT : T ≅ Pfrac := e ≪≫ Hs.isoPullback.symm
  have hTground : eT.hom ≫ piFrac = pullback.snd pE g := by
    calc
      _ = e.hom ≫ (Hs.isoPullback.inv ≫ piFrac) := Category.assoc _ _ _
      _ = e.hom ≫ pullback.snd πplane gk := congrArg (e.hom ≫ ·) Hs.isoPullback_inv_snd
      _ = _ := hL
  have hTbase : eT.hom ≫ fscalar = toY := by
    calc
      _ = e.hom ≫ (Hs.isoPullback.inv ≫ fscalar) := Category.assoc _ _ _
      _ = e.hom ≫ pullback.fst πplane gk := congrArg (e.hom ≫ ·) Hs.isoPullback_inv_fst
      _ = _ := hY
  let V := (Scheme.Modules.pullback fscalar).obj D₀
  let eQ : Qη ≅ (Scheme.Modules.pullback eT.hom).obj V :=
    (Scheme.Modules.pullbackCongr hTbase.symm).app D₀ ≪≫
      ((Scheme.Modules.pullbackComp eT.hom fscalar).app D₀).symm
  let _ : T.Over (Spec (CommRingCat.of L)) := ⟨pullback.snd pE g⟩
  let _ : Pfrac.Over (Spec (CommRingCat.of L)) := ⟨piFrac⟩
  let _ : eT.hom.IsOver (Spec (CommRingCat.of L)) := ⟨hTground⟩
  let eC := nativeSchemeIsoPullbackCohomologyEquiv L eT V Qη eQ 1
  let eScalar := nativePolynomialScalarPositiveTwistIso (Fin 3) k L n
  have hV : Subsingleton (Cohomology V 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eScalar 1).mpr
      (EPIShared.NativeOriginalSignedPlaneHOneZero.actual_original_signed_plane_HOne_zero L (n : ℤ))
  exact eC.toEquiv.subsingleton_congr.mpr hV

end
end BiranII.OriginalFirstSelectedFormalGenericPlaneHOneVanishing
