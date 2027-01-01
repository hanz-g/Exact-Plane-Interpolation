import BiranIIOriginalFirstPrebaseStrictWeightedHZero
import BiranIIOriginalFirstRelativeProperEtale

/-! The actual original strict Rees blowup weighted line H⁰ over any
ordinary marked configuration is the literal simultaneous weighted
closed evaluation kernel on its original base surface. The original
same marks, powers and ground maps are retained. -/
namespace BiranII.OriginalFirstPrebaseStrictWeightedSections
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesMarkedPiece
open BiranII.FirstStrictNativeReesProjInclusion HomogeneousLocalization

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseStrictMarkedPiece BiranII.FirstStrictNativeReesProjection
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

open BiranII.OriginalFirstPrebaseStrictNativeChart BiranII.OriginalFirstPrebaseStrictNativeOffChart
open BiranII.OriginalFirstStrictMarkedCentreCover BiranII.OriginalMarkedCoordinateRegularPair
open BiranII.NativeSelectedVerticalStructure BiranII.NativeIdealDirectImage
open scoped nonZeroDivisors


open BiranII.NativeOrdinaryMarkedReesWeightedImage BiranII.NativeWeightedBlowupHZero
open BiranII.NativeWeightedLineKernel
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped BigOperators


open BiranII.OriginalFirstPrebaseStrictWeightedImage
open BiranII.NativeWeightedBlowupHZero BiranII.NativeWeightedLineKernel
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection

open BiranII.OriginalFirstPrebaseStrictWeightedHZero BiranII.OriginalFirstRelativeProperEtale
theorem actual_original_first_prebase_strict_weighted_sections
    (hY : IsProper π)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i)))))
    [Fintype ι] (w : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
    let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((p a).ker)^w a
    let H := K.comap u
    let L := siteTensor ((Scheme.Modules.pullback u).obj D₀) H.sheaf
    let Lbase := siteTensor D₀ K.sheaf
    Nonempty (Γ(L,⊤) ≃ₗ[k] Γ(Lbase,⊤)) ∧
    Module.finrank k Γ(L,⊤) = Module.finrank k Γ(Lbase,⊤) ∧
    (Module.Finite k Γ(Lbase,⊤) → Module.Finite k Γ(L,⊤)) := by
  classical
  intro overY u overS K H L Lbase
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : (Ipre).subscheme.Over (Spec (CommRingCat.of k)) := overS
  have hProper : IsProper Pu := actual_original_first_glued_to_parameter_isProper_of_etale
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hY coord hEtale
  obtain ⟨eBl⟩ := actual_original_first_prebase_strict_weighted_hZero
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale w D₀ hD₀
  let _ : ∀ i, IsClosedImmersion (p i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
  have hSupport (i : ι) : (((p i).ker).support : Set ↥Y) = Set.range (p i) := by
    rw [Scheme.Hom.support_ker,(p i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i j => Disjoint (((p i).ker).support : Set ↥Y)
      (((p j).ker).support : Set ↥Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    exact (avoid i j hij.symm).mono_left (owns i)
  obtain ⟨eBase,_hEval⟩ := actual_native_finite_weighted_line_kernel
    k (Finset.univ : Finset ι) (fun i => (p i).ker) w K rfl hd D₀ hD₀
  let e : Γ(L,⊤) ≃ₗ[k] Γ(Lbase,⊤) := eBl.trans eBase.symm
  refine ⟨⟨e⟩,e.finrank_eq,?_⟩
  intro hF
  let _ : Module.Finite k Γ(Lbase,⊤) := hF
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

end
end BiranII.OriginalFirstPrebaseStrictWeightedSections
