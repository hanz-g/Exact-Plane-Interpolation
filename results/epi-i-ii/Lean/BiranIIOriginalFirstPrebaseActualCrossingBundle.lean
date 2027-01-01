import BiranIIOriginalFirstPrebaseActualAxisChartBundle
import BiranIIOriginalFirstFixedEtaleQuotientChart

/-! Exact native first prebase zero-chart normal form: the actual bundle
map cuts to the coordinate crossing x·(τ/x), and its quotient is an
étale Cartesian chart preserving the actual Γ quotient map. -/
namespace BiranII.OriginalFirstPrebaseActualCrossingBundle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstPrebaseCoordinateCoeff
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open scoped AlgebraicGeometry TensorProduct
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


open BiranII.OriginalFirstPrebaseCoordinateCenter BiranII.OriginalFirstPrebaseActualAxisNativeTensor


open BiranII.OriginalFirstPrebaseActualAxisChartBundle BiranII.OriginalFirstFixedEtaleQuotientChart

private theorem fixed_coordinate_chart_ring_comp
    {P S H : Type u} [CommRing P] [CommRing S] [CommRing H]
    {F : P →+* S} {c : S →+* H} {sub : P →+* P}
    (d : FixedTensorCoordinateChart F c sub) :
    c.comp F = d.η.comp sub := by
  have h : CommRingCat.ofHom F ≫ CommRingCat.ofHom c =
      CommRingCat.ofHom sub ≫ CommRingCat.ofHom d.η :=
    Spec.map_injective (by simpa only [Spec.map_comp] using d.cartesian.w)
  exact congrArg (fun a : CommRingCat.of P ⟶ CommRingCat.of H => a.hom) h

def originalFirstPrebaseActualCrossingBundle
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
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
    let sub : P →+* P := (TauCeti.coordinateBlowupSubst (R := k)
      (Set.univ : Set (Option (Fin 2))) (some pivot)).toRingHom
    let d : FixedTensorCoordinateChart F c sub := originalFirstPrebaseActualAxisChartBundle
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer hEtale pivot
    let I₀ : Ideal P := Ideal.span ({x * MvPolynomial.X none} : Set P)
    let Jτ : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    FixedEtaleQuotientChart d.η I₀ Jτ := by
  intro P S F x xS K hx he hX G H c sub d I₀ Jτ
  let a : P := MvPolynomial.X none
  have hsub : sub a = a * x :=
    TauCeti.coordinateBlowupSubst_X_of_mem (R := k) (Set.univ : Set (Option (Fin 2)))
      (some pivot) (Set.mem_univ (none : Option (Fin 2))) (by simp)
  have hF : F a = Polynomial.X := actual_original_first_prebase_coordinate_parameter coord
  have hc : c (F a) = d.η (sub a) := RingHom.congr_fun (fixed_coordinate_chart_ring_comp d) a
  have hproduct : d.η (x * a) = c Polynomial.X :=
    (congrArg d.η (mul_comm x a)).trans
      ((congrArg d.η hsub.symm).trans (hc.symm.trans (congrArg c hF)))
  have hMap : I₀.map d.η = Jτ := by
    change (Ideal.span ({x * a} : Set P)).map d.η = Ideal.span ({c Polynomial.X} : Set H)
    rw [Ideal.map_span, Set.image_singleton, hproduct]
  exact fixedEtaleQuotientChartOfMap d.η I₀ Jτ hMap d.étale

end
end BiranII.OriginalFirstPrebaseActualCrossingBundle
