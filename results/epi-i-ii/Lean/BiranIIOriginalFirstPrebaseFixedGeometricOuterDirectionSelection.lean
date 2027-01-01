import BiranIIOriginalFirstPrebaseFixedOuterDirectionSelection
import BiranIIOriginalFirstPrebaseOuterCount
import BiranIIOriginalFirstPrebaseShiftedLineSections

/-! FIXED original prebase strict component and its actual attaching
curve. Its genuine D₀⊗weighted vertical line, pulled to this same curve,
is the positive labelled twist. No direction-dependent second family
enters this source or target. -/
namespace BiranII.OriginalFirstPrebaseFixedGeometricOuterDirectionSelection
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

/-! Choose the fixed old strict surface, its actual line and ALL its
old attaching comparisons BEFORE choosing any new marked directions.
This roster is the genuine original old blowup, not a selected
second-family restriction with a hidden dependence on the motion. -/
open BiranII.OriginalFirstPrebaseFixedOuterRoster
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeSelectedMarkedDirectionCorner
open BiranII.NativeTopJetTraceMotion
open BiranII Module LinearMap
universe z
open BiranII.OriginalFirstPrebaseFixedOuterDirectionSelection
open BiranII.OriginalFirstPrebaseOuterCount BiranII.OriginalFirstPrebaseShiftedLineSections
theorem actual_original_first_prebase_fixed_geometric_outer_direction_selection
    [Fintype ι] [DecidableEq ι] [IsIntegral Y] [CharZero k]
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ)
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    {Marks : ι → Type z} (F : ∀ i, Finset (Marks i)) (n : ∀ i, Marks i → ℕ)
    (P₀ : ∀ i, Marks i → k × k) (hP₀ : ∀ i, Function.Injective (P₀ i)) :
    let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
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
      (eTrace : ∀ i, (Scheme.Modules.pullback (r i)).obj Mpre ≅
        (Scheme.Modules.pullback (eR i).hom).obj (BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingTwist k (weight i : ℤ)))
      (hGeom : ∀ i,
        IsPullback (Jreal i).subschemeι (r i) (emb i) Jstr.subschemeι ∧
        r i ≫ (Jstr.subschemeι ≫ toY) = base i ≫ p i ∧
        OriginalFirstPlaneCoordinates
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i (coord i) (hKer i) (eP i) ∧
        (eP i).hom ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) ∧
        IsPullback (Jreal i).subschemeι (eR i).hom (eP i).hom j ∧
        (eR i).hom ≫ BiranII.OriginalFirstPrebaseFixedOuterRoster.nativeOldRosterAttachingGround k = base i)
      (hFin : Module.Finite k Γ(Mpre,⊤)),
      let _ : Module.Finite k Γ(Mpre,⊤) := hFin
      let rFixed (i : ι) : Γ(Mpre,⊤) →ₗ[k] Layer k (weight i) := by
        let _ : (Jreal i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨base i⟩
        let _ : (r i).IsOver (Spec (CommRingCat.of k)) := ⟨by
          change r i ≫ (Jstr.subschemeι ≫ toY) ≫ π = base i
          rw [← Category.assoc, (hGeom i).2.1, Category.assoc, hbase, Category.comp_id]⟩
        exact nativeFixedOldAttachingLayerMap k (r i) Mpre (weight i) (eR i)
          (hGeom i).2.2.2.2.2 (eTrace i)
      let HOld (T : Finset ι) : ℤ :=
        let JV : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^
          (weight b + if b ∈ T then 1 else 0)
        let N : Jstr.subscheme.Modules := siteTensor
          ((Scheme.Modules.pullback (Jstr.subschemeι ≫ toY)).obj D₀)
          ((Scheme.Modules.pullback Jstr.subschemeι).obj JV.sheaf)
        (Module.finrank k Γ(N,⊤) : ℤ)
      (∀ T : Finset ι, outerCount rFixed T = HOld T) ∧
      ∃ P : ∀ i, Marks i → k × k,
        (∀ i, Function.Injective (P i)) ∧
        (∀ i a, P₀ i a ≠ 0 → P i a ≠ 0) ∧
        (∀ i : ι, ∃ a b t : k, ∃ ht : t ≠ 0,
          P i = movedJetMarks (P₀ i) a b t ht) ∧
        (∀ i, codim (range (selectedMovedTrace F n P weight i)) =
          codim (range (selectedMovedTrace F n P₀ weight i))) ∧
        (∀ i : ι,
          Module.finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => P i a.val) (weight i))) =
            Module.finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (weight i))) ∧
          Module.finrank k (Targets k (fun a : F i => n i a.val) ⧸
            range (atSites (fun a : F i => n i a.val) (fun a : F i => P i a.val) (weight i+1))) =
            Module.finrank k (Targets k (fun a : F i => n i a.val) ⧸
            range (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (weight i+1)))) ∧
        bestCorner HOld
          (fun i : ι => (codim (range (selectedMovedTrace F n P₀ weight i)) : ℤ))
          Finset.univ ∅
          (finrank k (accepted rFixed (fun i : ι => range (selectedMovedTrace F n P weight i)) Finset.univ) : ℤ) := by
  classical
  intro infK s GP PPlane U Jstr Jreal j Jw toY base Mpre overY overJ hFinite
  let _ : Infinite k := infK
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  obtain ⟨r,eP,eR,eTrace,hGeom,hFin,hSelect⟩ :=
    actual_original_first_prebase_fixed_outer_direction_selection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ weight hProper coord hKer hEtale
        F n P₀ hP₀ hFinite
  refine ⟨r,eP,eR,eTrace,hGeom,hFin,?_⟩
  intro finOld rFixed HOld
  let _ : Module.Finite k Γ(Mpre,⊤) := finOld
  have hOuterCount (T : Finset ι) : outerCount rFixed T = HOld T := by
    have hCount := actual_original_first_prebase_outer_count_sections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ hD₀ weight hFin r eR eTrace
        (fun i => (hGeom i).1) (fun i => (hGeom i).2.1)
        (fun i => (hGeom i).2.2.2.2.2) T
    have hShift := (actual_original_first_prebase_shifted_line_sections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale D₀ hD₀ weight T).2
    exact hCount.trans (congrArg (fun n : ℕ => (n : ℤ)) hShift)
  refine ⟨hOuterCount,?_⟩
  obtain ⟨P,hInj,hNon,hMotion,hCodim,hNums,hBest⟩ := hSelect
  refine ⟨P,hInj,hNon,hMotion,hCodim,hNums,?_⟩
  rw [show outerCount rFixed = HOld from funext hOuterCount] at hBest
  exact hBest
end
end BiranII.OriginalFirstPrebaseFixedGeometricOuterDirectionSelection
