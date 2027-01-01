import BiranIIOriginalFirstPhysicalSecondAffineRees
import BiranIIOriginalFirstPhysicalSecondCenterTauCover

namespace BiranII.OriginalFirstPhysicalSecondAffineOffSupport
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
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

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)



open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))

local notation "Z" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPhysicalSecondAffineRees BiranII.OriginalAbsoluteFirstCenterOffSupportProj
local notation "J2" => (originalFirstPhysicalSecondAffineIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_first_physical_second_affine_ideal_is_unit_off_support
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens)
    (hV : Disjoint (V.val : Set ↥(Z t D)) ((Jcenter t r M D).support : Set ↥(Z t D))) :
    J2 t r M D V = ⊤ := by
  let X : Scheme.{u} := Z t D
  let C : CommRingCat.{u} := Γ(X, V.val)
  let J : X.IdealSheafData := Jcenter t r M D
  let K : Ideal C := J.ideal V
  have hz : PrimeSpectrum.zeroLocus (K : Set C) = ∅ := by
    apply Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro x hx
    have hloc : V.property.fromSpec x ∈ X.zeroLocus (U := V.val) K ∩ V.val :=
      (Set.ext_iff.mp (V.property.fromSpec_image_zeroLocus (K : Set C)) _).mp ⟨x, hx, rfl⟩
    have ht : V.property.fromSpec x ∈ J.support :=
      (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) hloc.2).mpr hloc.1
    exact (Set.disjoint_left.mp hV hloc.2 ht).elim
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp hz

theorem actual_first_physical_second_coeff_projection_isIso_off_support
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens)
    (hV : Disjoint (V.val : Set ↥(Z t D)) ((Jcenter t r M D).support : Set ↥(Z t D))) :
    IsIso (Proj.toSpecCoeff (R := Γ(Z t D, V.val)) (grade (J2 t r M D V))) := by
  let C : CommRingCat.{u} := Γ(Z t D, V.val)
  let K : Ideal C := J2 t r M D V
  let g := Proj.toSpecCoeff (R := C) (grade K)
  have hK : K = ⊤ := actual_first_physical_second_affine_ideal_is_unit_off_support (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D V hV
  have hZ : PrimeSpectrum.zeroLocus (K : Set C) = ∅ :=
    PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr hK
  have hU : Disjoint (⊤ : (Spec C).Opens).carrier (PrimeSpectrum.zeroLocus (K : Set C)) := by
    rw [hZ]
    exact Set.disjoint_empty _
  have hi : IsIso (g ∣_ (⊤ : (Spec C).Opens)) :=
    actual_affine_rees_restrict_isIso_of_disjoint_zero_locus K ⊤ hU
  change IsIso g
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun _ : PUnit.{0} => (⊤ : (Spec C).Opens))
    (by simp) fun _ => ?_
  exact (MorphismProperty.isomorphisms.iff _).mpr hi

open BiranII.OriginalFirstPhysicalSecondCenterTauCover

local notation "off₂" => (originalFirstPhysicalSecondCenterOffSupport
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

/-- The original second affine Rees projection is the identity on every
base open inside the complement of the actual marked center. -/
theorem actual_second_affine_rees_restrict_avoiding_isIso
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens)
    (O : (Z t D).Opens) (hO : O ≤ off₂ t r M D) :
    IsIso ((Proj.toSpecCoeff (R := Γ(Z t D, V.val)) (grade (J2 t r M D V))) ∣_
      (V.property.fromSpec ⁻¹ᵁ O)) := by
  let X : Scheme.{u} := Z t D
  let C : CommRingCat.{u} := Γ(X, V.val)
  let J : X.IdealSheafData := Jcenter t r M D
  let K : Ideal C := J.ideal V
  let j : Spec C ⟶ X := V.property.fromSpec
  change IsIso ((Proj.toSpecCoeff (R := C) (grade K)) ∣_ (j ⁻¹ᵁ O))
  apply actual_affine_rees_restrict_isIso_of_disjoint_zero_locus K
  refine Set.disjoint_left.mpr ?_
  intro x hx hK
  have himg : j x ∈ X.zeroLocus (U := V.val) K ∩ V.val :=
    (Set.ext_iff.mp (V.property.fromSpec_image_zeroLocus (K : Set C)) _).mp ⟨x, hK, rfl⟩
  have hs : j x ∈ J.support :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) himg.2).mpr himg.1
  have ho : j x ∈ O := hx
  have hn : j x ∉ J.support := hO ho
  exact hn hs


end
end BiranII.OriginalFirstPhysicalSecondAffineOffSupport
