import BiranIIOriginalFirstPrebaseActualAxisRegularity
import BiranIIOriginalFirstPrincipalOpenSchemeImage
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! On the actual original variable Rees chart, the scheme-theoretic
image of the complement of the exceptional pivot in the actual
parameter-zero cut is precisely the opposing ratio axis. -/
namespace BiranII.OriginalFirstPrebaseActualOffPivotImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstPrebaseCoordinateCoeff
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hp : Set.range (p i) ⊆ Set.range v)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "ρ" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstPrebaseActualAxisChartBundle

open BiranII.OriginalFirstPrebaseActualAxisReadback
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.OriginalFirstPrebaseActualAxisRegularity
open BiranII.OriginalFirstPrincipalOpenSchemeImage
open BiranII.OriginalFirstPrebaseCoordinateCenter


theorem actual_original_first_prebase_off_pivot_scheme_image
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (_hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial A
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : P := MvPolynomial.X (some pivot)
    let xS : S := F x
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let hx : x ∈ K := Ideal.subset_span ⟨some pivot, Set.mem_univ _, rfl⟩
    let he : K.map F = J := actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer
    let hX : xS ∈ J := he ▸ Ideal.mem_map_of_mem F hx
    let G := reesAlgebra.grade J
    let H := HomogeneousLocalization.Away G (reesAlgebra.monomialDegreeOne hX)
    let c : S →+* H := algebraMap S H
    let hτ := actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (p := p)
      (hbase := hbase) (i := i) (I := I) (avoid := avoid) (hI := hI) (hp := hp)
    let s : H := HomogeneousLocalization.Away.mk G
      (reesAlgebra.monomialDegreeOne_mem_grade hX) 1
      (reesAlgebra.monomialDegreeOne hτ)
      (by simpa using reesAlgebra.monomialDegreeOne_mem_grade hτ)
    let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let B : Ideal H := Ideal.span ({s} : Set H)
    let q : H →+* H ⧸ D := Ideal.Quotient.mk D
    let L := Localization.Away (q (c xS))
    let ℓ := Spec.map (CommRingCat.ofHom (algebraMap (H ⧸ D) L))
    let j := Spec.map (CommRingCat.ofHom q)
    let jB := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk B))
    IsOpenImmersion ℓ ∧ ℓ.opensRange = PrimeSpectrum.basicOpen (q (c xS)) ∧
      RingHom.ker ((algebraMap (H ⧸ D) L).comp q) = B ∧ (ℓ ≫ j).ker = jB.ker := by
  intro P S F x xS K hx he hX G H c hτ s D B q L ℓ j jB
  have hAxes : IsLeftRegular (Ideal.Quotient.mk B (c xS)) ∧
      RingHom.ker q = Ideal.span ({c xS} : Set H) ⊓ B :=
    (actual_original_first_prebase_axes_and_cut_intersection
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer _hEtale pivot).2
  have hD : D = Ideal.span ({c xS} : Set H) ⊓ B :=
    (Ideal.mk_ker (I := D)).symm.trans hAxes.2
  have hO : IsOpenImmersion ℓ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (H ⧸ D)) (q (c xS))
  have hR : ℓ.opensRange = PrimeSpectrum.basicOpen (q (c xS)) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (H ⧸ D)) (q (c xS))
  have hComp : ℓ ≫ j = Spec.map (CommRingCat.ofHom ((algebraMap (H ⧸ D) L).comp q)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap (H ⧸ D) L)) ≫ Spec.map (CommRingCat.ofHom q) = _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨hO, hR, off_pivot_kernel_exact D (c xS) s hD hAxes.1, ?_⟩
  rw [hComp]
  exact off_pivot_scheme_image_kernel_exact D (c xS) s hD hAxes.1

end
end BiranII.OriginalFirstPrebaseActualOffPivotImage
