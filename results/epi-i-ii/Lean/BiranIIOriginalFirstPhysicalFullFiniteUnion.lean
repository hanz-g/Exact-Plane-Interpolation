import BiranIIOriginalFirstPhysicalZeroBaseChange
import BiranIIOriginalFirstPrebaseWholeZeroFibreIdeal
import BiranIIFiniteSchematicUnionFlat
import BiranIIFiniteSchematicUnionClosedAmbient

/-! The entire original physical K-cut first degeneration is the actual finite schematic union. -/
namespace BiranII.OriginalFirstPhysicalFullFiniteUnion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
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

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalCommonPrincipalParameterZero
open BiranII.OriginalPointedCoordinateGraph

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

open BiranII.OriginalFirstPhysicalZeroBaseChange


open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseWholeZeroFibreIdeal BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.FiniteSchematicUnionFlat BiranII.FiniteSchematicUnionClosedAmbient
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalSurfaceAffineLabel

local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "finiteI" => (strictI ⊓ ⨅ i : ι, Scheme.Hom.ker (emb i))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_first_physical_full_finite_union
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hProper : IsProper Pu)
    (hCoordinates : ∀ i : ι, ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A i,
      (RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) ∧
      Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fBase : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let F₀ : Scheme.{u} := pullback Pu z₀
    ∃ (a : F ⟶ F₀) (s : (strictI).subscheme ⟶ F₀),
      IsPullback a fBase (pullback.snd Pu z₀) (Spec.map g) ∧
      a ≫ m₀ = (pullback.fst pE sZero ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t) ∧
      s ≫ m₀ = (strictI).subschemeι ∧
      ((pullback.fst a s).ker ⊓ ⨅ i : ι, (pullback.fst a (pullback.fst uY (p i))).ker) =
        (⊥ : F.IdealSheafData) := by
  classical
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ F₀
  obtain ⟨a,HK,ha⟩ := actual_original_first_physical_zero_is_base_change_of_prebase_fibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  obtain ⟨s,hs⟩ := actual_original_first_prebase_strict_surface_image_factors_through_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let e (i : ι) : pullback uY (p i) ⟶ F₀ := pullback.fst uY (p i)
  let P : Option ι → Scheme.{u} := fun x => x.elim (strictI).subscheme (fun i => pullback uY (p i))
  let q : ∀ i, P i ⟶ F₀
    | none => s
    | some i => e i
  let _ : IsClosedImmersion (m₀) := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hWhole : (m₀).ker = finiteI :=
    actual_original_first_prebase_whole_zero_fibre_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper hCoordinates
  have hComp : (⨅ i, (q i ≫ m₀).ker) = (m₀).ker := by
    rw [iInf_option]
    change (s ≫ m₀).ker ⊓ (⨅ i : ι, (e i ≫ m₀).ker) = (m₀).ker
    rw [hs, Scheme.IdealSheafData.ker_subschemeι]
    exact hWhole.symm
  have hPre : (⨅ i, (q i).ker) = (⊥ : F₀.IdealSheafData) :=
    schematic_union_inside_closed_ambient (m₀) P q hComp
  let _ : ∀ i, QuasiCompact (q i) := by
    intro i
    cases i with
    | none =>
      have hc : IsClosedImmersion (s ≫ m₀) := hs.symm ▸
        inferInstanceAs (IsClosedImmersion (strictI).subschemeι)
      let _ : IsClosedImmersion (s ≫ m₀) := hc
      let _ : IsClosedImmersion s := IsClosedImmersion.of_comp_isClosedImmersion s (m₀)
      exact inferInstanceAs (QuasiCompact s)
    | some i =>
      let _ : IsClosedImmersion (e i) :=
        actual_original_first_prebase_exceptional_fibre_closed
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i
      exact inferInstanceAs (QuasiCompact (e i))
  let _ : Flat a := MorphismProperty.of_isPullback (P := @Flat) HK.flip
    (coefficient_field_specMap_flat K g)
  let _ : Fintype (Option ι) := Fintype.ofFinite _
  let _ : Small.{u} (Option ι) := small_map (Fintype.equivFin (Option ι))
  have hcut := finite_schematic_union_flat_base_change P q hPre a
  rw [iInf_option] at hcut
  exact ⟨a,s,HK,ha,hs,hcut⟩

end
end BiranII.OriginalFirstPhysicalFullFiniteUnion
