import BiranIIOriginalFirstPrebaseActualAxisReadback
import BiranIIOriginalFirstDistinctCoordinateRegular
import BiranIIOriginalFirstPrincipalMappedQuotientRegular
import BiranIIOriginalFirstRegularAxisIdealIntersection

/-! On the genuine original native variable chart, the actual two
labelled axes are cross-regular and their scheme-theoretic union is
the actual zero cut. No identification with a global strict
transform, or coverage of the global fibre, is asserted here. -/
namespace BiranII.OriginalFirstPrebaseActualAxisRegularity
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
open BiranII.OriginalFirstDistinctCoordinateRegular
open BiranII.OriginalFirstPrincipalMappedQuotientRegular
open BiranII.OriginalFirstRegularAxisIdealIntersection


theorem actual_original_first_prebase_axes_and_cut_intersection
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
    let _f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of P) :=
      Spec.map (CommRingCat.ofHom F)
    let _sub : P →+* P := (TauCeti.coordinateBlowupSubst (R := k)
      (Set.univ : Set (Option (Fin 2))) (some pivot)).toRingHom
    let hτ := actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (p := p)
      (hbase := hbase) (i := i) (I := I) (avoid := avoid) (hI := hI) (hp := hp)
    let s : H := HomogeneousLocalization.Away.mk G
      (reesAlgebra.monomialDegreeOne_mem_grade hX) 1
      (reesAlgebra.monomialDegreeOne hτ)
      (by simpa using reesAlgebra.monomialDegreeOne_mem_grade hτ)
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({c xS} : Set H)) s) ∧
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({s} : Set H)) (c xS)) ∧
    RingHom.ker (Ideal.Quotient.mk (Ideal.span ({c Polynomial.X} : Set H))) =
      Ideal.span ({c xS} : Set H) ⊓ Ideal.span ({s} : Set H) := by
  intro P S F x xS K hx he hX G H c f sub hτ s
  let y : P := MvPolynomial.X none
  let d : FixedTensorCoordinateChart F c sub := originalFirstPrebaseActualAxisChartBundle
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
    (hI := hI) (avoid := avoid) (hp := hp) coord hKer _hEtale pivot
  let η : P →+* H := d.η
  have hE : Etale (Spec.map (CommRingCat.ofHom η)) := d.étale
  have hQ : IsPullback (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom η))
      f (Spec.map (CommRingCat.ofHom sub)) := d.cartesian
  have hRead : η x = c xS ∧ η y = s :=
    actual_original_first_prebase_cartesian_axes_readback
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer _hEtale pivot η hQ
  have hxreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({y} : Set P)) x) :=
    distinct_variable_regular_in_quotient (k := k) (σ := Option (Fin 2))
      (i := none) (j := some pivot) (by simp)
  have hyreg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({x} : Set P)) y) :=
    distinct_variable_regular_in_quotient (k := k) (σ := Option (Fin 2))
      (i := some pivot) (j := none) (by simp)
  let R (a b : H) : Prop := IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set H)) b)
  have hXreg₀ : R (η y) (η x) := regular_image_mod_image_span (P := P) (H := H) η hE y x hxreg
  have hSreg₀ : R (η x) (η y) := regular_image_mod_image_span (P := P) (H := H) η hE x y hyreg
  have hXreg : R s (c xS) := Eq.mp (congrArg₂ R hRead.2 hRead.1) hXreg₀
  have hSreg : R (c xS) s := Eq.mp (congrArg₂ R hRead.1 hRead.2) hSreg₀
  have hBundled : CommRingCat.ofHom F ≫ CommRingCat.ofHom c =
      CommRingCat.ofHom sub ≫ CommRingCat.ofHom η :=
    Spec.map_injective (by simpa only [Spec.map_comp] using hQ.w)
  have hRing : c.comp F = η.comp sub :=
    congrArg (fun a : CommRingCat.of P ⟶ CommRingCat.of H => a.hom) hBundled
  have hsub : sub y = y * x :=
    TauCeti.coordinateBlowupSubst_X_of_mem (R := k) (Set.univ : Set (Option (Fin 2)))
      (some pivot) (Set.mem_univ (none : Option (Fin 2))) (by simp)
  have hF : F y = Polynomial.X := actual_original_first_prebase_coordinate_parameter coord
  have hprod : c xS * s = c Polynomial.X :=
    (congrArg₂ (· * ·) hRead.1.symm hRead.2.symm).trans
      ((map_mul η x y).symm.trans ((congrArg η (mul_comm x y)).trans
        ((congrArg η hsub.symm).trans ((RingHom.congr_fun hRing y).symm.trans (congrArg c hF)))))
  have hAxes : Ideal.span ({c xS} : Set H) ⊓ Ideal.span ({s} : Set H) =
      Ideal.span ({c xS} : Set H) * Ideal.span ({s} : Set H) :=
    span_axes_inf_eq_mul (a := c xS) (b := s) hSreg
  refine ⟨hSreg, hXreg, ?_⟩
  rw [Ideal.mk_ker, hAxes, Ideal.span_singleton_mul_span_singleton, hprod]

end
end BiranII.OriginalFirstPrebaseActualAxisRegularity
