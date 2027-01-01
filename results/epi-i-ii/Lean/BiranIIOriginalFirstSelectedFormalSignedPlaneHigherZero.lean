import BiranIIOriginalFirstSelectedFormalUnweightedAllDegree
import BiranIIOriginalFirstSelectedFormalHigherFromZero
import BiranIINativeFormalPlaneSignedHigherZero
import BiranIINativeStandardProjectivePlaneIntegral

/-! Same chosen first formal l, literal signed plane D≥−2, every nonnegative vertical mask. Actual all-degree unweighted comparison and actual higher all-mask linear equivalence transfer the signed plane higher vanishing. -/
namespace BiranII.OriginalFirstSelectedFormalSignedPlaneHigherZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalSelectedFormalBranchFlat
open BiranII.OriginalFirstSelectedFormalUnweightedAllDegree BiranII.OriginalFirstSelectedFormalHigherFromZero
open BiranII.OriginalFirstSelectedFormalHigherWeightIncrement
open BiranII.NativeFormalPlaneSignedHigherZero BiranII.NativeStandardProjectivePlaneIntegral
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

def FormalSignedFirstHigherZeroData (k : Type u) [Field k] {T : Scheme.{u}}
    (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k))) (D Q : T.Modules) (q : ℕ) : Prop :=
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  Subsingleton (Cohomology D (q+2)) ∧ Subsingleton (Cohomology Q (q+2))

variable (k : Type u) [Field k]
local notation "DVR" => (PowerSeries k)
local notation "PG" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
private abbrev signedPlaneCoeff (K : Type u) [Field K] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecCoeff (R := K) (MvPolynomial.homogeneousSubmodule (Fin 3) K)
local notation "πplane" => (signedPlaneCoeff k)
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "tau" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* DVR) PowerSeries.X)))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k DVR)))

theorem actual_original_first_selected_formal_signed_plane_higher_zero
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Proj PG))
    (hbase : ∀ i, p i ≫ πplane = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Proj PG) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ πplane = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback πplane (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := πplane) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {R : Type u} [CommRing R] [Algebra k R]
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of DVR) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = tau)
    (sV : Finset ι) (nV : ι → ℕ) (d : ℤ) (hd : -2 ≤ d) (q : ℕ)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := πplane) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) :
    let Zb := originalFirstGluedRees (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let proj : Zb ⟶ pullback πplane (originalParameterProjection k) :=
      originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let Pu := originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    let oldMark (i : ι) := originalSurfaceZeroRosterMark (π := πplane) (p := p) (hbase := hbase) i
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let rT := pullback.snd pE l
    let pZ : T ⟶ Zb := (pullback.fst pE l ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Proj PG := pZ ≫ (proj ≫ pullback.fst πplane (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ a ∈ sV, (((oldMark a).ker).comap proj) ^ nV a
    let D := (Scheme.Modules.pullback toY).obj (Proj.twistingSheaf PG d)
    let Q := siteTensor D ((Scheme.Modules.pullback pZ).obj JV.sheaf)
    FormalSignedFirstHigherZeroData k rT D Q q := by
  classical
  intro Zb proj Pu oldMark X₀ pX X' pE T rT pZ toY JV D Q
  let _ : IsIntegral (Proj PG) :=
    actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let _ : IsProper πplane := original_projective_plane_to_coefficient_isProper k
  have hCov : (⨆ i : Fin 3, Proj.basicOpen PG (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PG MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let D₀ : (Proj PG).Modules := Proj.twistingSheaf PG d
  have hD₀ : HasNativeCofinalFrames D₀ :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov d
  let YR := pullback πplane gk
  let rYR : YR ⟶ Spec (CommRingCat.of DVR) := pullback.snd πplane gk
  let DR : YR.Modules := (Scheme.Modules.pullback (pullback.fst πplane gk)).obj D₀
  let _ : T.Over (Spec (CommRingCat.of DVR)) := ⟨rT⟩
  let _ : YR.Over (Spec (CommRingCat.of DVR)) := ⟨rYR⟩
  have hH : FormalFirstUnweightedAllDegreeComparison k rT rYR D DR (q+2) :=
    actual_original_first_selected_formal_unweighted_all_degree
      (π := πplane) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl D₀ hD₀ coord hKer hEt (q+2)
  obtain ⟨eH⟩ := hH
  have hStep : FormalHigherWeightStep k rT D Q q :=
    actual_original_first_selected_formal_higher_from_zero
      (π := πplane) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl sV nV D₀ hD₀ coord hKer hEt q
  obtain ⟨eStep⟩ := hStep
  have hDR : Subsingleton (Cohomology DR (q+2)) :=
    actual_native_formal_plane_signed_higher_zero k d hd q
  have hD : Subsingleton (Cohomology D (q+2)) := eH.toEquiv.subsingleton_congr.mpr hDR
  exact ⟨hD,eStep.toEquiv.subsingleton_congr.mpr hD⟩

end
end BiranII.OriginalFirstSelectedFormalSignedPlaneHigherZero
