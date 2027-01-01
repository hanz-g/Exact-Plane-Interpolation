import BiranIINativePolynomialProjectiveScalarSignedTwist
import BiranIINativeFormalClosedVerticalWeightedHOneFinite
import BiranIINativeSchemeIsoPullbackCohomology
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! The original formal base Y_R of the literal signed polynomial
plane line, not a new model chosen independently. The true scalar
Cartesian scheme iso transfers actual signed O(D) H¹=0 from the
coefficient domain. The true vertical closed marked weighted ideal
then gives finite H¹ on Y_R by the actual native closed evaluation LES.
This does not use or claim first codim3 direct-image acyclicity. -/
namespace BiranII.NativeFormalPlaneClosedVerticalWeightedHOneFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection BiranII.NativeClosedLineDiagram
open BiranII.NativePolynomialProjectiveScalarTwist BiranII.NativeFormalClosedVerticalWeightedHOneFinite
open BiranII.NativeSchemeIsoPullbackCohomology
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

variable (k : Type u) [Field k]
local notation "DVR" => (PowerSeries k)
local notation "PG" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "RG" => (MvPolynomial.homogeneousSubmodule (Fin 3) DVR)
private abbrev formalSignedPlaneCoeff (K : Type u) [Field K] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecCoeff (R := K) (MvPolynomial.homogeneousSubmodule (Fin 3) K)
local notation "πplane" => (formalSignedPlaneCoeff k)
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k DVR)))
local notation "tau" => (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (PowerSeries.C : k →+* DVR) PowerSeries.X)))

theorem actual_native_formal_base_plane_signed_HOne_zero_finite
    (D : ℤ) :
    let YR : Scheme.{u} := pullback πplane gk
    let DR : YR.Modules := (Scheme.Modules.pullback (pullback.fst πplane gk)).obj (Proj.twistingSheaf PG D)
    let _ : YR.Over (Spec (CommRingCat.of DVR)) := ⟨pullback.snd πplane gk⟩
    Subsingleton (Cohomology DR 1) ∧ Module.Finite DVR (Cohomology DR 1) := by
  intro YR DR overYR
  let _ : YR.Over (Spec (CommRingCat.of DVR)) := overYR
  let PR : Scheme.{u} := Proj RG
  let fscalar : PR ⟶ Proj PG := nativePolynomialProjectiveScalarProjection (Fin 3) k DVR
  let piR : PR ⟶ Spec (CommRingCat.of DVR) := Proj.toSpecCoeff (R := DVR) RG
  have H := actual_native_polynomial_projective_scalar_cartesian (Fin 3) k DVR
  let e : YR ≅ PR := H.isoPullback.symm
  have hGround : e.hom ≫ piR = pullback.snd πplane gk := H.isoPullback_inv_snd
  have hBase : e.hom ≫ fscalar = pullback.fst πplane gk := H.isoPullback_inv_fst
  let D₀ : (Proj PG).Modules := Proj.twistingSheaf PG D
  let V : PR.Modules := (Scheme.Modules.pullback fscalar).obj D₀
  let eL : DR ≅ (Scheme.Modules.pullback e.hom).obj V :=
    (Scheme.Modules.pullbackCongr hBase.symm).app D₀ ≪≫
      ((Scheme.Modules.pullbackComp e.hom fscalar).app D₀).symm
  let _ : PR.Over (Spec (CommRingCat.of DVR)) := ⟨piR⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of DVR)) := ⟨hGround⟩
  let eC : Cohomology DR 1 ≃ₗ[DVR] Cohomology V 1 :=
    nativeSchemeIsoPullbackCohomologyEquiv DVR e V DR eL 1
  have hZero : Subsingleton (Cohomology DR 1) := eC.toEquiv.subsingleton_congr.mpr
    (actual_native_fin3_scalar_pullback_signed_HOne_zero k DVR D)
  let _ : Subsingleton (Cohomology DR 1) := hZero
  exact ⟨hZero,Module.Finite.of_surjective (0 : DVR →ₗ[DVR] Cohomology DR 1)
    (fun x => ⟨0, Subsingleton.elim _ x⟩)⟩

theorem actual_native_formal_plane_closed_vertical_weighted_HOne_finite
    {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Proj PG))
    (hbase : ∀ i, p i ≫ πplane = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Proj PG) [∀ i, IsOpenImmersion (v i)]
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    (ρ : pullback πplane gk ⟶ pullback πplane (originalParameterProjection k))
    (hρY : ρ ≫ pullback.fst πplane (originalParameterProjection k) = pullback.fst πplane gk)
    (hρS : ρ ≫ pullback.snd πplane (originalParameterProjection k) = pullback.snd πplane gk ≫ tau)
    (Hρ : IsPullback ρ (pullback.snd πplane gk) (pullback.snd πplane (originalParameterProjection k)) tau)
    (sV : Finset ι) (nV : ι → ℕ) (D : ℤ) :
    let YR : Scheme.{u} := pullback πplane gk
    let m₀ : ι → (Spec (CommRingCat.of k) ⟶ pullback πplane (originalParameterProjection k)) := originalSurfaceZeroRosterMark (π := πplane) (p := p) (hbase := hbase)
    let K : YR.IdealSheafData := (∏ i ∈ sV, ((m₀ i).ker)^nV i).comap ρ
    let DR : YR.Modules := (Scheme.Modules.pullback (pullback.fst πplane gk)).obj (Proj.twistingSheaf PG D)
    let _ : YR.Over (Spec (CommRingCat.of DVR)) := ⟨pullback.snd πplane gk⟩
    HasNativeCofinalFrames DR ∧
      Module.Finite DVR Γ(nativePushPullLine K.subschemeι DR,⊤) ∧
      Module.Finite DVR (Cohomology (siteTensor DR K.sheaf) 1) := by
  classical
  intro YR m₀ K DR overYR
  let _ : YR.Over (Spec (CommRingCat.of DVR)) := overYR
  let _ : IsProper πplane := original_projective_plane_to_coefficient_isProper k
  have hCov : (⨆ i : Fin 3, Proj.basicOpen PG (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PG MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let D₀ : (Proj PG).Modules := Proj.twistingSheaf PG D
  have hD₀ : HasNativeCofinalFrames D₀ :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov D
  obtain ⟨hFrame,hJet,hFin⟩ := actual_native_formal_closed_vertical_weighted_HOne_finite
    k πplane p hbase A v avoid owns ρ hρY hρS Hρ sV nV D₀ hD₀
  have hOld : Module.Finite DVR (Cohomology DR 1) :=
    (actual_native_formal_base_plane_signed_HOne_zero_finite k D).2
  exact ⟨hFrame,hJet,hFin hOld⟩

end
end BiranII.NativeFormalPlaneClosedVerticalWeightedHOneFinite
