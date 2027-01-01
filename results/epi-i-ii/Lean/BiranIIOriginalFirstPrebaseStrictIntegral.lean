import BiranIIOriginalFirstPrebaseStrictNativeChart
import BiranIIOriginalFirstPrebaseStrictNativeOffChart
import BiranIIOriginalFirstStrictMarkedCentreCover
import BiranIIOriginalMarkedCoordinateRegularPair
import BiranIISelectedNativeVerticalIntegralCover


/-! The genuine original S0 marked chart is open Cartesian over the
same original surface affine map v_i, with Bl_(ker ρ_i)(Spec A_i)
as the actual native Rees chart. This is not another base or mark. -/
namespace BiranII.OriginalFirstPrebaseStrictIntegral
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

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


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
open BiranII.SelectedNativeVerticalIntegralCover TopologicalSpace
open scoped nonZeroDivisors

/-! The actual strict first surface is integral, and has an
actual point over the complement of all original old marked points.
The nonempty complement is proved from the same coordinate kernel:
if there is an old mark, its first regular coordinate distinguishes
the generic prime of its chart. Empty roster is also included. -/
theorem actual_original_first_prebase_strict_integral_and_off_mark
    [IsIntegral Y] (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    IsIntegral (Ipre).subscheme ∧
      ∃ x : (Ipre).subscheme, u x ∉ ⋃ i, Set.range (p i) := by
  classical
  intro u
  let R : ι → CommRingCat.{u} := fun i => CommRingCat.of (A i)
  let J : ∀ i, Ideal (R i) := fun i => RingHom.ker (AlgHom.toRingHom (ρi i))
  let D : Y.IdealSheafData := ⨅ i, (p i).ker
  let U : ι → Y.Opens := fun i => (v i).opensRange
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  obtain ⟨hIdeal,hW,hCov,_hSep⟩ :=
    actual_original_first_strict_marked_centre_cover
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have hW' : W = D.support.compl := hW
  have hWne : Nonempty ↥W.toScheme := by
    cases isEmpty_or_nonempty ι with
    | inl hEmpty =>
      let _ : IsEmpty ι := hEmpty
      have hD : D = ⊤ := by
        apply top_unique
        apply le_iInf
        intro i
        exact isEmptyElim i
      have hWT : W = ⊤ := by
        rw [hW',hD,Scheme.IdealSheafData.support_top]
        exact Opens.ext (Set.compl_empty : (∅ : Set ↥Y)ᶜ = Set.univ)
      exact ⟨⟨genericPoint Y,by rw [hWT]; exact Opens.mem_top _⟩⟩
    | inr hNe =>
      obtain ⟨i⟩ := hNe
      let zPoint : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
      obtain ⟨z,_hz⟩ := owns i ⟨zPoint,rfl⟩
      let _ : Nonempty ↥(Spec (R i)) := ⟨z⟩
      let _ : IsIntegral (Spec (R i)) := isIntegral_of_isOpenImmersion (v i)
      let _ : IsDomain (R i) := (affine_isIntegral_iff (R i)).mp inferInstance
      let a : R i := coord i (MvPolynomial.X (0 : Fin 2))
      have hReg := actual_original_marked_coordinate_regular_pair (coord i) (ρi i) (hKer i) (hEtale i)
      have ha : a ∈ J i := hReg.1
      have ha0 : a ≠ 0 := (isRegular_iff_mem_nonZeroDivisors.mpr hReg.2.2.2.1).ne_zero
      let η : ↥(Spec (R i)) := ⟨⊥,Ideal.isPrime_bot⟩
      have hs : ((D.comap (v i)).support : Set ↥(Spec (R i))) =
          PrimeSpectrum.zeroLocus ((J i : Ideal (R i)) : Set (R i)) := by
        rw [hIdeal i,Scheme.IdealSheafData.coe_support_ofIdealTop,
          Ideal.map_eq_image_of_surjective _ (ConcreteCategory.bijective_of_isIso
            (Scheme.ΓSpecIso (R i)).inv).2]
        exact Spec_zeroLocus_eq_zeroLocus (R := R i) (J i : Set (R i))
      have hη : v i η ∉ D.support := by
        intro h
        have hηD : η ∈ ((D.comap (v i)).support : Set ↥(Spec (R i))) := by
          rw [Scheme.IdealSheafData.support_comap]
          exact h
        rw [hs] at hηD
        exact ha0 (Ideal.mem_bot.mp ((PrimeSpectrum.mem_zeroLocus η (J i : Set (R i))).mp hηD ha))
      exact ⟨⟨v i η,by rw [hW']; exact hη⟩⟩
  obtain ⟨off,HO,_hOff,hRange⟩ :=
    actual_original_first_prebase_strict_native_off_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have hChart (i : ι) : ∃ l : Proj (grade (J i)) ⟶ (Ipre).subscheme,
      IsPullback (Proj.toSpecCoeff (R := R i) (grade (J i))) l (v i) u ∧
      IsOpenImmersion l :=
    actual_original_first_prebase_strict_native_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i (coord i) (hKer i) (hEtale i)
  choose l hCart _hOpen using hChart
  have hIpre : IsIntegral (Ipre).subscheme :=
    actual_selected_vertical_is_integral_by_its_native_rees_cover u D U W hW hWne hCov R J
      v (fun i => inferInstance) (fun i => rfl) l off hCart HO hIdeal
  obtain ⟨z⟩ := hWne
  have hProj : off ≫ u = W.ι := HO.w.symm.trans (Category.id_comp _)
  have hProjz : u (off z) = W.ι z := by
    exact (Scheme.Hom.comp_apply off u z).symm.trans
      (congrArg (fun (g : W.toScheme ⟶ Y) => g z) hProj)
  refine ⟨hIpre,off z,?_⟩
  have hz : u (off z) ∈ (W : Set ↥Y) := hProjz.symm ▸ z.property
  rw [hRange] at hz
  exact hz

end
end BiranII.OriginalFirstPrebaseStrictIntegral
