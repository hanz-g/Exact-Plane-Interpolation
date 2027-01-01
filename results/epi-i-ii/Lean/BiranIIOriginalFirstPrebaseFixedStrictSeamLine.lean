import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIIOriginalFirstPlaneCoordinateWitness
import BiranIINativeSelectedAttachingHyperplanePullback
import EPIActualNativePullbackTensorCofinalIso
import BiranIINativePullbackTrivialOnFrame

/-! FIXED original prebase strict component and its actual attaching
curve. Its genuine D₀⊗weighted vertical line, pulled to this same curve,
is the positive labelled twist. No direction-dependent second family
enters this source or target. -/
namespace BiranII.OriginalFirstPrebaseFixedStrictSeamLine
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
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))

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
open EPI.ActualNativeFrameTransport EPI.ActualNativeRegularIdealPullback

theorem actual_original_first_prebase_fixed_strict_seam_line
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (s : Finset ι) (weight : ι → ℕ)
    (hProper : IsProper Pu) (i : ι) (hi : i ∈ s)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let n := weight i
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun j => F (MvPolynomial.X j)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    let PLine : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule
      {a : Option (Fin 2) // a ≠ none} k)
    let _g : Proj (Gri i) ⟶ PPlane :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jreal := ((U.ι ≫ m₀).ker).comap (emb i)
    let j : PLine ⟶ PPlane := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base : Jreal.subscheme ⟶ Spec (CommRingCat.of k) :=
      Jreal.subschemeι ≫ pullback.snd uY (p i)
    let Mpre : Jstr.subscheme.Modules := siteTensor
      ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀)
      ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    ∃ r : Jreal.subscheme ⟶ Jstr.subscheme,
      IsPullback Jreal.subschemeι r (emb i) Jstr.subschemeι ∧
      r ≫ (Jstr.subschemeι ≫ toY) = base ≫ p i ∧
      ∃ (eP : pullback uY (p i) ≅ PPlane)
        (eR : Jreal.subscheme ≅ PLine),
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
        eP.hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback Jreal.subschemeι eR.hom eP.hom j ∧
        eR.hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule
          {a : Option (Fin 2) // a ≠ none} k) = base ∧
        Nonempty ((Scheme.Modules.pullback r).obj Mpre ≅
          (Scheme.Modules.pullback eR.hom).obj (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (n : ℤ))) := by
  intro n P S F x hJ hx GP PPlane PLine _g U Jreal j Jstr Jw toY base Mpre
  obtain ⟨r,Hr,hr,b,hb,eP,he,eg,eR,H,_eD,_eV,eBoth⟩ :=
    actual_original_first_prebase_attaching_D0_weighted_vertical_trace
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ s weight hProper i hi coord hKer hEtale
  let D := (Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀
  let Q := (Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf
  let A₀ := (Scheme.Modules.pullback r).obj D
  let B₀ := (Scheme.Modules.pullback base).obj ((Scheme.Modules.pullback (p i)).obj D₀)
  let A₁ := (Scheme.Modules.pullback (Jreal.subschemeι ≫ emb i)).obj Jw.sheaf
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule
    {a : Option (Fin 2) // a ≠ none} k) (n : ℤ)
  let B₁ := (Scheme.Modules.pullback eR.hom).obj T
  have hJw : RegularPrincipalAroundEveryPoint Jw :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) s weight
  have hQ : HasNativeCofinalFrames Q :=
    pullback_hasNativeCofinalFrames Jstr.subschemeι Jw.sheaf (ideal_hasNativeCofinalFrames Jw hJw)
  have hD : HasNativeCofinalFrames D := pullback_hasNativeCofinalFrames (Jstr.subschemeι ≫ toY) D₀ hD₀
  obtain ⟨eSplit⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames r D Q hD hQ
  let eQ : (Scheme.Modules.pullback r).obj Q ≅ A₁ :=
    (pullbackComp r Jstr.subschemeι).app Jw.sheaf ≪≫ (pullbackCongr Hr.w.symm).app Jw.sheaf
  obtain ⟨eW⟩ := eBoth
  obtain ⟨ePt⟩ := actual_native_point_fibre_trivial (p i) D₀ hD₀
  let O := SheafOfModules.unit Jreal.subscheme.ringCatSheaf
  let eB : B₀ ≅ O := (Scheme.Modules.pullback base).mapIso ePt ≪≫ EPIPaperI.CriticalNativeUnitPullbackStructural.nativePullbackUnitIso base
  let eL : (Scheme.Modules.pullback r).obj Mpre ≅ B₁ :=
    eSplit ≪≫ TauCeti.SheafOfModules.tensorProductCongrRight Jreal.subscheme.sheaf (M := A₀) eQ ≪≫
      eW ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft Jreal.subscheme.sheaf (N := B₁) eB ≪≫
        TauCeti.SheafOfModules.tensorProductUnitIsoLeft Jreal.subscheme.sheaf B₁
  have hR : eR.hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule
      {a : Option (Fin 2) // a ≠ none} k) = base := by
    rw [← actual_native_attaching_hyperplane_ground k, ← Category.assoc]
    rw [← H.w,Category.assoc,eg]
  refine ⟨r,Hr,hr,eP,eR,?_,eg,H,hR,⟨eL⟩⟩
  exact ⟨b,hb,he⟩

end
end BiranII.OriginalFirstPrebaseFixedStrictSeamLine
