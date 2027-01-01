import BiranIIOriginalFirstPrebaseFixedStrictSeamLine
import BiranIIOriginalFirstPrebaseStrictWeightedFinite

/-! FIXED original prebase strict component and its actual attaching
curve. Its genuine D₀⊗weighted vertical line, pulled to this same curve,
is the positive labelled twist. No direction-dependent second family
enters this source or target. -/
namespace BiranII.OriginalFirstPrebaseFixedOuterRoster
open BiranII.OriginalFirstPrebaseAttachingD0
open BiranII.OriginalFirstGlobalWeightedModuleOnChart
open BiranII.OriginalFirstPrebaseAttachingTwist
open BiranII.OriginalFirstPrebaseAttachingTwist BiranII.OriginalFirstPrebaseAttachingD0
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPrebaseAttachingProjectiveLine BiranII.OriginalAttachingNativeTwistingIso
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization


open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel BiranII.ProjectiveLabelledHyperplaneIdeal


open BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis BiranII.OriginalFirstPrebaseAttachingHyperplaneOnTau
open BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
open BiranII.FiniteIdealSheafOpenCover


open BiranII.OriginalFirstPrebaseAttachingHyperplaneIdeal
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
open BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
open BiranII.ProjectiveLabelledHyperplaneClosed

open BiranII.OriginalFirstPrebaseAttachingWeightedTrace
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.NativeSelectedAttachingHyperplanePullback
open BiranII.NativePullbackTrivialOnFrame
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeFrameTransport BiranII.NativeCofinalSiteTensorFrame

open BiranII.OriginalFirstPrebaseFixedStrictSeamLine
open BiranII.OriginalFirstPrebaseStrictWeightedFinite

/-- Rigid exact same labelled old projective line and its native twist. -/
def nativeOldRosterAttachingLine (K : Type u) [Field K] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} K)

def nativeOldRosterAttachingTwist (K : Type u) [Field K] (d : ℤ) :
    (nativeOldRosterAttachingLine K).Modules :=
  Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} K) d

/-- The coefficient projection on the very same old labelled projective
line, elaborated in a small rigid context. -/
def nativeOldRosterAttachingGround (K : Type u) [Field K] :
    nativeOldRosterAttachingLine K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecCoeff (R := K) (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} K)

/-! Choose the fixed old strict surface, its actual line and ALL its
old attaching comparisons BEFORE choosing any new marked directions.
This roster is the genuine original old blowup, not a selected
second-family restriction with a hidden dependence on the motion. -/
theorem actual_original_first_prebase_fixed_outer_roster
    [Fintype ι] [IsIntegral Y]
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ)
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    let s : Finset ι := Finset.univ
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jreal (i : ι) := Jstr.comap (emb i)
    let j : (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k) ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base (i : ι) := (Jreal i).subschemeι ≫ pullback.snd uY (p i)
    let Mpre : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀)
      ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨(Jstr.subschemeι ≫ toY) ≫ π⟩
    Module.Finite k Γ(D₀,⊤) →
    ∃ (r : ∀ i, (Jreal i).subscheme ⟶ Jstr.subscheme)
      (eP : ∀ i, pullback uY (p i) ≅ PPlane)
      (eR : ∀ i, (Jreal i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k))
      (_eTrace : ∀ i, (Scheme.Modules.pullback (r i)).obj Mpre ≅
        (Scheme.Modules.pullback (eR i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight i : ℤ))),
      (∀ i,
        IsPullback (Jreal i).subschemeι (r i) (emb i) Jstr.subschemeι ∧
        r i ≫ (Jstr.subschemeι ≫ toY) = base i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP i) ∧
        (eP i).hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback (Jreal i).subschemeι (eR i).hom (eP i).hom j ∧
        (eR i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = base i) ∧
      Module.Finite k Γ(Mpre,⊤) := by
  classical
  intro s GP PPlane U Jstr Jreal j Jw toY base Mpre overY overS hFinite
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overS
  have hEach (i : ι) :
      ∃ (r : (Jreal i).subscheme ⟶ Jstr.subscheme)
        (eP : pullback uY (p i) ≅ PPlane) (eR : (Jreal i).subscheme ≅ (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingLine k)),
        Nonempty ((Scheme.Modules.pullback r).obj Mpre ≅
          (Scheme.Modules.pullback eR.hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight i : ℤ))) ∧
        IsPullback (Jreal i).subschemeι r (emb i) Jstr.subschemeι ∧
        r ≫ (Jstr.subschemeι ≫ toY) = base i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) eP ∧
        eP.hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback (Jreal i).subschemeι eR.hom eP.hom j ∧
        eR.hom ≫ nativeOldRosterAttachingGround k = base i := by
    obtain ⟨r,Hr,hr,eP,eR,hCoord,hP,H,hR,hTrace⟩ :=
      actual_original_first_prebase_fixed_strict_seam_line
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ s weight hProper i (Finset.mem_univ i)
        (coord i) (hKer i) (hEtale i)
    exact ⟨r,eP,eR,hTrace,Hr,hr,hCoord,hP,H,hR⟩
  choose r eP eR hEach' using hEach
  let eTrace (i : ι) := Classical.choice (hEach' i).1
  have hFin : Module.Finite k Γ(Mpre,⊤) :=
    actual_original_first_prebase_strict_weighted_sections_finite
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale s weight D₀ hD₀ hFinite
  exact ⟨r,eP,eR,eTrace,fun i => (hEach' i).2,hFin⟩

end
end BiranII.OriginalFirstPrebaseFixedOuterRoster
