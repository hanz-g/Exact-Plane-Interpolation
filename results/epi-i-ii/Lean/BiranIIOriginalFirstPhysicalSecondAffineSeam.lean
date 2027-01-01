import BiranIIOriginalFirstPhysicalSecondAffineSeamLiftIso

namespace BiranII.OriginalFirstPhysicalSecondAffineSeam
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

open BiranII.OriginalFirstPhysicalSecondAffineOffSupport
open BiranII.OriginalFirstPhysicalSecondCenterTauCover

local notation "off₂" => (originalFirstPhysicalSecondCenterOffSupport
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "P₂" t:arg r:arg M:arg D:arg V:arg => (Proj (grade (J2 t r M D V)))
local notation "b₂" => (originalFirstPhysicalSecondAffineProjection
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPhysicalSecondAffineSeamProjectionEquality BiranII.OriginalFirstPhysicalSecondAffineSeamProjectionRestriction
open BiranII.OpenChartOffSupportSeam

local notation "coef" t:arg r:arg M:arg D:arg V:arg =>
  (originalSecondAffineSeamCoeff V (Jcenter t r M D))

local notation "coeffIso" => (actual_seam_coeff_isIso_on_avoiding_open (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))

def originalSecondAffineSeamLift
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens)
    (O : (Z t D).Opens) (hV : O ≤ V.val) (hO : O ≤ off₂ t r M D) :
    O.toScheme ⟶ P₂ t r M D V := by
  let j : Spec Γ(Z t D, V.val) ⟶ Z t D := V.property.fromSpec
  let _ : IsOpenImmersion j :=
    IsAffineOpen.isOpenImmersion_fromSpec (X := Z t D) (U := V.val) V.property
  exact offSupportSeamLift j O (hV.trans V.property.opensRange_fromSpec.ge)
    (coef t r M D V) (coeffIso t r M D V O hO)

local notation "γ" => (originalSecondAffineSeamLift (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_second_affine_seam_cartesian
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens)
    (O : (Z t D).Opens) (hV : O ≤ V.val) (hO : O ≤ off₂ t r M D) :
    IsPullback (γ t r M D V O hV hO) (𝟙 O.toScheme) (b₂ t r M D V) O.ι := by
  let j : Spec Γ(Z t D, V.val) ⟶ Z t D := V.property.fromSpec
  let _ : IsOpenImmersion j :=
    IsAffineOpen.isOpenImmersion_fromSpec (X := Z t D) (U := V.val) V.property
  let coeffProj₂ : P₂ t r M D V ⟶ Spec Γ(Z t D, V.val) := coef t r M D V
  have hUV : O ≤ j.opensRange := hV.trans V.property.opensRange_fromSpec.ge
  have hIso : IsIso (coeffProj₂ ∣_ (j ⁻¹ᵁ O)) := coeffIso t r M D V O hO
  have H : IsPullback (γ t r M D V O hV hO) (𝟙 O.toScheme) (coeffProj₂ ≫ j) O.ι :=
    offSupportSeam_cartesian j O hUV coeffProj₂ hIso
  have hProj : coeffProj₂ ≫ j = b₂ t r M D V :=
    actual_seam_coeff_over_original_base (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid)
      (owns := owns) t r M D V
  exact Eq.mp (congrArg (fun p₀ : P₂ t r M D V ⟶ Z t D =>
    IsPullback (γ t r M D V O hV hO) (𝟙 O.toScheme) p₀ O.ι) hProj) H

end
end BiranII.OriginalFirstPhysicalSecondAffineSeam
