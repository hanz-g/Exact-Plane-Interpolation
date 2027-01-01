import BiranIIOriginalFirstPrebaseActualCrossingInOriginalFibre
import BiranIIOriginalFirstPhysicalZeroBaseChange
import BiranIIActualLocalEtaleChartBaseChange

/-! The original marked first crossing chart, with its literal native
coordinate product τ=x·(τ/x), stays open and étale on the actual first
physical cut. The original map to the absolute fibre and the same scalar
map from k to C/(t) are retained. -/
namespace BiranII.OriginalFirstPhysicalCrossingChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalFirstAffineParameterZeroFibre BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstStandardReesZeroFibre BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstFixedEtaleQuotientChart
open BiranII.OriginalFirstPrebaseActualCrossingBundle
open BiranII.OriginalFirstPrebaseActualAxisChartBundle
open BiranII.OriginalFirstPrebaseCoordinateCoeff
open BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstFixedTensorCoordinateBundle

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre
open BiranII.OriginalFirstPhysicalZeroBaseChange BiranII.ActualLocalEtaleChartBaseChange

local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

theorem actual_original_first_crossing_chart_on_physical_zero
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2)
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let P := MvPolynomial (Option (Fin 2)) k
    let F : P →+* Polynomial (A i) := originalFirstPrebaseCoordinateCoeff coord
    let x : P := MvPolynomial.X (some pivot)
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let hx : x ∈ K := Ideal.subset_span ⟨some pivot, Set.mem_univ _, rfl⟩
    let he : K.map F = Jb i := actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hX : F x ∈ Jb i := he ▸ Ideal.mem_map_of_mem F hx
    let H := Hi i hX
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let sub : P →+* P := (TauCeti.coordinateBlowupSubst (R := k)
      (Set.univ : Set (Option (Fin 2))) (some pivot)).toRingHom
    let d : FixedTensorCoordinateChart F c sub := originalFirstPrebaseActualAxisChartBundle
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
    let I₀ : Ideal P := Ideal.span ({x * MvPolynomial.X none} : Set P)
    let Jτ : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let cut : FixedEtaleQuotientChart d.η I₀ Jτ := originalFirstPrebaseActualCrossingBundle
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
    let κ : k →+* P ⧸ I₀ := (Ideal.Quotient.mk I₀).comp MvPolynomial.C
    let bnd := originalFirstPrebaseActualCrossingInOriginalFibre
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer hEtale pivot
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
    let Q : Scheme.{u} := Spec (CommRingCat.of (P ⧸ I₀))
    let β : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ pullback Pu z₀ := bnd.inclusion
    let η : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ Q := Spec.map (CommRingCat.ofHom cut.θ)
    let pQ : Q ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom κ)
    ∃ a : F ⟶ pullback Pu z₀,
      IsPullback a fBase (pullback.snd Pu z₀) (Spec.map g) ∧
      a ≫ pullback.fst Pu z₀ =
        (pullback.fst pE sZero ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t) ∧
      ∃ e : pullback a β ⟶ pullback pQ (Spec.map g),
        IsOpenImmersion (pullback.fst a β) ∧ Etale e ∧
        IsPullback (pullback.snd a β) e η (pullback.fst pQ (Spec.map g)) ∧
        e ≫ pullback.snd pQ (Spec.map g) = pullback.fst a β ≫ fBase := by
  intro P F₀ x K₀ hx he hX H c sub d I₀ Jτ cut κ bnd S X₀ pX X' pE C uE J K j g
    sZero F fBase z₀ Q β η pQ
  obtain ⟨a,HA,ha⟩ := actual_original_first_physical_zero_is_base_change_of_prebase_fibre
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E
  let _ : IsOpenImmersion β := bnd.isOpen
  let _ : Etale η := cut.étale
  have hGround : β ≫ pullback.snd Pu z₀ = η ≫ pQ := bnd.over_ground
  exact ⟨a,HA,ha,actual_local_etale_chart_remains_etale_after_ground_change
    a fBase (pullback.snd Pu z₀) (Spec.map g) β η pQ HA hGround⟩

end
end BiranII.OriginalFirstPhysicalCrossingChart
