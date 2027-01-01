import BiranIIOriginalFirstPrebaseExceptionalWeightedTrace
import BiranIIVerticalFrameOnMarkedOpenPreimage

namespace BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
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
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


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

open BiranII.OriginalAttachingNativeTwistingIso

open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.VerticalFrameOnMarkedOpenPreimage

theorem actual_original_first_prebase_own_marked_leg_open (i : ι) :
    IsOpenImmersion (leg i) := by
  have Hleg := actual_original_first_glued_chart_cartesian (π := π) (A := A)
    (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hleg
    (inferInstance : IsOpenImmersion ((tag i).baseOpen.ι))

theorem actual_original_vertical_pullback_cofinal_on_its_marked_open
    (sV : Finset ι) (wV : ι → ℕ) (i : ι) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    {T X : Scheme.{u}} (j : T ⟶ X) (f : X ⟶ Zb)
    (b : T ⟶ pullback uY (p i)) (hRead : j ≫ f = b ≫ emb i) :
    let _ : IsOpenImmersion (leg i) :=
      actual_original_first_prebase_own_marked_leg_open
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i
    let U : X.Opens := f ⁻¹ᵁ (leg i).opensRange
    let Jw : (Zb).IdealSheafData := ∏ d ∈ sV, ((mark d).ker.comap proj) ^ wV d
    let Vline : X.Modules := (Scheme.Modules.pullback f).obj Jw.sheaf
    ∃ (jU : T ⟶ U.toScheme) (fU : U.toScheme ⟶ Proj (Gri i)),
      jU ≫ U.ι = j ∧ fU ≫ leg i = U.ι ≫ f ∧
        HasNativeCofinalFrames ((Scheme.Modules.restrictFunctor U.ι).obj Vline) := by
  intro hOpen U Jw Vline
  let g : Proj (Gri i) ⟶ Zb := leg i
  obtain ⟨b₀,hb₀⟩ := actual_original_first_prebase_exceptional_factors_own_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  have hf : j ≫ f = (b ≫ b₀) ≫ g :=
    hRead.trans ((congrArg (b ≫ ·) hb₀.symm).trans (Category.assoc b b₀ g).symm)
  let _ : IsOpenImmersion g := hOpen
  let F : MvPolynomial (Option (Fin 2)) k →+* Polynomial (A i) :=
    originalFirstPrebaseCoordinateCoeff coord
  let x : Option (Fin 2) → Polynomial (A i) := fun a => F (MvPolynomial.X a)
  have hJ : Ideal.span (Set.range x) = Jb i :=
    BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
  let y : Option (Fin 2) → reesAlgebra (Jb i) := fun a => monomialDegreeOne (hx a)
  have hy : ∀ a, y a ∈ (Gri i) 1 := fun a => monomialDegreeOne_mem_grade (hx a)
  have hyC : (⨆ a, Proj.basicOpen (Gri i) (y a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (Gri i) y (irrelevant_eq_span_monomialDegreeOne hJ).le
  let TW := Proj.twistingSheaf (Gri i) (wV i : ℤ)
  have hTW : HasNativeCofinalFrames TW := proj_hasNativeCofinalFrames y hy hyC (wV i : ℤ)
  obtain ⟨eW⟩ := actual_first_original_weighted_module_on_marked_rees
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) sV wV i hi x hx hJ
  exact vertical_frames_over_original_open_preimage j f g (b ≫ b₀) hf Jw.sheaf TW eW hTW

end
end BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
