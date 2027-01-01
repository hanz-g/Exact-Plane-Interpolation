import BiranIIOriginalFirstPrebaseHigherWeightIncrement
import EPIActualPullbackOpenFrame

/-! On the identical original first strict surface, repeatedly use the
actual closed exceptional P¹ increment to remove all nonnegative
weights from higher cohomology. The zero-weight line is still the
literal original pulled product line, not a different surface. -/
namespace BiranII.OriginalFirstPrebaseHigherWeightFromZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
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


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage


open BiranII.OriginalFirstPrebaseExceptionalSupport

open BiranII
open BiranII.OriginalFirstPrebaseExceptionalPairwiseDisjoint BiranII.OriginalFirstPrebaseExceptionalLabelKernel
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.NativeFixedOuterCountSections BiranII.NativeCentralFixedOuterLayerMap
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeCofinalSiteTensorFrame
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeFrameTransport
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra


open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPrebaseFixedStrictSeamLine
open BiranII.OriginalFirstPrebaseStrictVerticalIdeal
open BiranII.NativeOldWeightedLineShift BiranII.NativeRetainedExceptionalHigherIncrement
open EPI.ActualNativeRegularIdealPullback
open TauCeti.AlgebraicGeometry.Scheme.Modules

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalFirstPrebaseHigherWeightIncrement

omit [Finite ι] in
private theorem allNaturalWeightsFromZero
    (P : (ι → ℕ) → Prop) [Fintype ι] [DecidableEq ι]
    (hzero : P (fun _ => 0))
    (hstep : ∀ (w : ι → ℕ) (i : ι), P w →
      P (fun j => w j + if j = i then 1 else 0))
    (w : ι → ℕ) : P w := by
  classical
  have go : ∀ n : ℕ, ∀ w : ι → ℕ, (∑ j, w j) = n → P w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn
      by_cases hz : ∀ j, w j = 0
      · have hw : w = (fun _ => 0) := funext hz
        rw [hw]
        exact hzero
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        let w' : ι → ℕ := fun j => if j = i then w j - 1 else w j
        have hw : (fun j => w' j + if j = i then 1 else 0) = w := by
          funext j
          by_cases h : j = i
          · subst j
            simp only [w',ite_eq_left rfl]
            exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)
          · simp only [w',ite_eq_right h,Nat.add_zero]
        have hsum : (∑ j, w j) = (∑ j, w' j) + 1 := by
          calc
            _ = ∑ j, (w' j + if j = i then 1 else 0) :=
              congrArg (fun t : ι → ℕ => ∑ j, t j) hw.symm
            _ = _ := by
              rw [Finset.sum_add_distrib]
              simp
        have hlt : (∑ j, w' j) < n := by omega
        have hP := ih (∑ j, w' j) hlt w' rfl
        rw [← hw]
        exact hstep w' i hP
  exact go (∑ j, w j) w rfl

theorem actual_original_first_prebase_higher_weight_from_zero
    [Fintype ι] [DecidableEq ι] [IsIntegral Y]
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (weight : ι → ℕ)
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    (d : ℕ) :
    let s : Finset ι := Finset.univ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jstr : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ weight b
    let Jzero : (Zb).IdealSheafData := ∏ b ∈ s, ((mark b).ker.comap proj) ^ (0 : ℕ)
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let u := Jstr.subschemeι ≫ toY
    let D := (Scheme.Modules.pullback u).obj D₀
    let Mpre := siteTensor D ((Scheme.Modules.pullback Jstr.subschemeι).obj Jw.sheaf)
    let Mzero := siteTensor D ((Scheme.Modules.pullback Jstr.subschemeι).obj Jzero.sheaf)
    OldWeightedHigherIncrementResult k (u ≫ π) Mpre Mzero d ∧
      OldWeightedHigherIncrementResult k (u ≫ π) Mpre D d := by
  classical
  intro s U Jstr Jw Jzero toY u D Mpre Mzero
  let L (w : ι → ℕ) : Jstr.subscheme.Modules :=
    siteTensor D ((Scheme.Modules.pullback Jstr.subschemeι).obj
      (∏ b ∈ s, ((mark b).ker.comap proj) ^ w b).sheaf)
  let P (w : ι → ℕ) : Prop :=
    OldWeightedHigherIncrementResult k (u ≫ π) (L w) (L (fun _ => 0)) d
  have hzero : P (fun _ => 0) := by
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    exact ⟨LinearEquiv.refl k _⟩
  have hstep (w : ι → ℕ) (i : ι) (hP : P w) :
      P (fun j => w j + if j = i then 1 else 0) := by
    have hInc := actual_original_first_prebase_higher_weight_increment
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
      (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      D₀ hD₀ w hProper coord hKer hEtale i d
    change OldWeightedHigherIncrementResult k (u ≫ π)
      (L (fun j => w j + if j = i then 1 else 0)) (L w) d at hInc
    let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    obtain ⟨eInc⟩ := hInc
    obtain ⟨eOld⟩ := hP
    exact ⟨eInc.trans eOld⟩
  have hW : OldWeightedHigherIncrementResult k (u ≫ π) Mpre Mzero d :=
    allNaturalWeightsFromZero P hzero hstep weight
  have hJ1 : Jzero = (1 : (Zb).IdealSheafData) := by
    simp only [Jzero,pow_zero,Finset.prod_const_one]
  have hJ : Jzero = (⊤ : (Zb).IdealSheafData) :=
    hJ1.trans Scheme.IdealSheafData.one_eq_top
  have eJ : Jzero.sheaf ≅ SheafOfModules.unit (Zb).ringCatSheaf := by
    rw [hJ]
    exact asIso (⊤ : (Zb).IdealSheafData).sheafι
  let eUnit : (Scheme.Modules.pullback Jstr.subschemeι).obj Jzero.sheaf ≅
      SheafOfModules.unit Jstr.subscheme.ringCatSheaf :=
    (Scheme.Modules.pullback Jstr.subschemeι).mapIso eJ ≪≫
      EPI.ActualPullbackOpenFrame.pullbackUnitIso Jstr.subschemeι
  let eZero : Mzero ≅ D :=
    TauCeti.SheafOfModules.tensorProductCongrRight Jstr.subscheme.sheaf (M := D) eUnit ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoRight Jstr.subscheme.sheaf D
  let _ : Jstr.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  obtain ⟨eW⟩ := hW
  exact ⟨⟨eW⟩,⟨eW.trans (cohomologyBaseLinearEquivOfIso k eZero (d+2))⟩⟩

end
end BiranII.OriginalFirstPrebaseHigherWeightFromZero
