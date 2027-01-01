import BiranIIOriginalFirstPhysicalSecondAffineOffSupport

namespace BiranII.OriginalFirstPhysicalSecondAffineSeamProjectionRestriction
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

open BiranII.OriginalFirstPhysicalSecondAffineOffSupport
open BiranII.OriginalFirstPhysicalSecondCenterTauCover

local notation "off₂" => (originalFirstPhysicalSecondCenterOffSupport
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_seam_coeff_isIso_on_avoiding_open
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens)
    (O : (Z t D).Opens) (hO : O ≤ off₂ t r M D) :
    let X : Scheme.{u} := Z t D
    let C : CommRingCat.{u} := Γ(X, V.val)
    let K : Ideal C := (Jcenter t r M D).ideal V
    let j : Spec C ⟶ X := V.property.fromSpec
    let proj₂ : Proj (grade K) ⟶ Spec C := Proj.toSpecCoeff (R := C) (grade K)
    IsIso (proj₂ ∣_ (j ⁻¹ᵁ O)) := by
  let X : Scheme.{u} := Z t D
  let J : X.IdealSheafData := Jcenter t r M D
  let C : CommRingCat.{u} := Γ(X, V.val)
  let K : Ideal C := J.ideal V
  let j : Spec C ⟶ X := V.property.fromSpec
  let proj₂ : Proj (grade K) ⟶ Spec C := Proj.toSpecCoeff (R := C) (grade K)
  let U : (Spec C).Opens := j ⁻¹ᵁ O
  have hU : Disjoint (U : Set ↥(Spec C)) (PrimeSpectrum.zeroLocus (K : Set C)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hK
    have himg : j x ∈ X.zeroLocus (U := V.val) K ∩ V.val :=
      (Set.ext_iff.mp (V.property.fromSpec_image_zeroLocus (K : Set C)) _).mp ⟨x, hK, rfl⟩
    have hs : j x ∈ J.support :=
      (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) himg.2).mpr himg.1
    have hjo : j x ∈ O := hx
    exact hO hjo hs
  change IsIso (proj₂ ∣_ U)
  exact actual_affine_rees_restrict_isIso_of_disjoint_zero_locus K U hU

end
end BiranII.OriginalFirstPhysicalSecondAffineSeamProjectionRestriction
