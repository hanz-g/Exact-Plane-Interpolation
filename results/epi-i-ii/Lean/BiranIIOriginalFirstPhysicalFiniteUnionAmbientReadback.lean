import BiranIIOriginalFirstPhysicalFullFiniteUnion
import BiranIIClosedPullbackKernelOverAmbient

namespace BiranII.OriginalFirstPhysicalFiniteUnionAmbientReadback
open BiranII.ClosedPullbackKernelOverAmbient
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

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_first_physical_union_in_ambient_ideal_form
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
    let _g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let _fBase : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let _F₀ : Scheme.{u} := pullback Pu z₀
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let B : F ⟶ Zb := fCut ≫ c
    (strictI).comap B ⊓ (⨅ i : ι, (emb i).ker.comap B) = (⊥ : F.IdealSheafData) := by
  intro S X₀ pX X' pE C uE J K j g sZero F fBase z₀ F₀ fCut c B
  obtain ⟨u,s,_H,hu,hs,hF⟩ :=
    BiranII.OriginalFirstPhysicalFullFiniteUnion.actual_original_first_physical_full_finite_union
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E hProper hCoordinates
  have hB : u ≫ m₀ = B := hu.trans (Category.assoc fCut (pullback.fst pX E.ι) (pullback.fst Pu (mu t)))
  let _ : IsClosedImmersion (m₀) := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsClosedImmersion (s ≫ m₀) := hs.symm ▸
    inferInstanceAs (IsClosedImmersion (strictI).subschemeι)
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp_isClosedImmersion s (m₀)
  have hStr : (pullback.fst u s).ker = (strictI).comap B := by
    rw [closed_pullback_kernel_over_ambient u s m₀, hB, hs,
      Scheme.IdealSheafData.ker_subschemeι]
  have hE (i : ι) :
      (pullback.fst u (pullback.fst uY (p i))).ker = (emb i).ker.comap B := by
    let e := pullback.fst uY (p i)
    let _ : IsClosedImmersion e :=
      actual_original_first_prebase_exceptional_fibre_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i
    change (pullback.fst u e).ker = (e ≫ m₀).ker.comap B
    rw [closed_pullback_kernel_over_ambient u e m₀, hB]
  exact ((congrArg₂ (· ⊓ ·) hStr (iInf_congr hE)).symm).trans hF

end
end BiranII.OriginalFirstPhysicalFiniteUnionAmbientReadback
