import BiranIIOriginalFirstPhysicalSecondBaseRefinement

/-! Transport the actual second-center ideal along the same original open
refinement. Each summand comes from the Cartesian square of its own
original marked section before taking the finite intersection. -/
namespace BiranII.OriginalFirstPhysicalSecondPrincipalAffineRefinement
open BiranII.OriginalFirstPhysicalSecondBaseRefinement
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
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




universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondCenterTransportBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))

local notation "B" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "inc" h:arg => (Scheme.homOfLE (physicalSecondCenterTransportBase R) h)
local notation "cmp" => (originalFirstPhysicalSecondBaseRefinement (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

/-- A genuine affine chart stays affine on the actual principal refinement, without changing the second-center map. -/
theorem actual_original_second_principal_refinement_preimage_affine
    (t : R) (D : (physicalSecondCenterTransportBase R).Opens) (δ : R)
    (h : (PrimeSpectrum.basicOpen δ : (physicalSecondCenterTransportBase R).Opens) ≤ D)
    (V : (B t D).affineOpens) :
    IsAffineOpen ((cmp t h) ⁻¹ᵁ V.val) := by
  let E : (physicalSecondCenterTransportBase R).Opens := PrimeSpectrum.basicOpen δ
  let X : Scheme.{u} := B t D
  let X' : Scheme.{u} := B t E
  let α : E.toScheme ⟶ D.toScheme := inc h
  let β : X' ⟶ X := cmp t h
  let u : X ⟶ D.toScheme := pullback.snd (f t) D.ι
  let u' : X' ⟶ E.toScheme := pullback.snd (f t) E.ι
  have hαcomp : α ≫ D.ι = E.ι :=
    Scheme.homOfLE_ι (physicalSecondCenterTransportBase R) h
  let _ : IsOpenImmersion (α ≫ D.ι) :=
    hαcomp.symm ▸ (inferInstanceAs (IsOpenImmersion E.ι))
  let _ : IsOpenImmersion α := IsOpenImmersion.of_comp α D.ι
  have H : IsPullback u' β α u :=
    (actual_original_first_physical_second_base_refinement_cartesian (π := π)
      (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t h).flip
  let _ : IsOpenImmersion β :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H
      (inferInstanceAs (IsOpenImmersion α))
  have hR : β.opensRange = u ⁻¹ᵁ α.opensRange := by
    simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H (⊤ : E.toScheme.Opens)
  have hα : α.opensRange = D.ι ⁻¹ᵁ E := Scheme.opensRange_homOfLE h
  let c : Γ(physicalSecondCenterTransportBase R, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv δ
  let b : Γ(X, ⊤) := (u ≫ D.ι).appTop c
  have he : (physicalSecondCenterTransportBase R).basicOpen c = E :=
    basicOpen_eq_of_affine (R := CommRingCat.of R) δ
  have hβ : β.opensRange = X.basicOpen b := by
    calc
      β.opensRange = u ⁻¹ᵁ α.opensRange := hR
      _ = u ⁻¹ᵁ D.ι ⁻¹ᵁ E := congrArg (fun W : D.toScheme.Opens => u ⁻¹ᵁ W) hα
      _ = (u ≫ D.ι) ⁻¹ᵁ E := (Scheme.Hom.comp_preimage u D.ι E).symm
      _ = (u ≫ D.ι) ⁻¹ᵁ (physicalSecondCenterTransportBase R).basicOpen c :=
        congrArg (fun W : (physicalSecondCenterTransportBase R).Opens =>
          (u ≫ D.ι) ⁻¹ᵁ W) he.symm
      _ = X.basicOpen b := Scheme.preimage_basicOpen_top (u ≫ D.ι) c
  change IsAffineOpen (β ⁻¹ᵁ V.val)
  apply (β.isAffineOpen_iff_of_isOpenImmersion (U := β ⁻¹ᵁ V.val)).mp
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hβ, inf_comm]
  rw [← Scheme.basicOpen_res X b (homOfLE (show V.val ≤ (⊤ : X.Opens) from le_top)).op]
  exact V.property.basicOpen _

end
end BiranII.OriginalFirstPhysicalSecondPrincipalAffineRefinement
