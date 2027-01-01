import BiranIIOriginalFirstPrebaseActualAxisNativeTensor
import BiranIIOriginalFirstFixedTensorCoordinateBundle
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! Named exact original native chart together with the fixed-typed
Cartesian/étale witness. The literal original Proj map is independent. -/
namespace BiranII.OriginalFirstPrebaseActualAxisChartBundle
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


def originalFirstPrebaseActualAxisChartBundle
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
    FixedTensorCoordinateChart F c sub := by
  intro P S F x xS K hx he hX G H c sub
  let _ : Algebra P S := F.toAlgebra
  let L := Localization.Away x
  let B := K.affineBlowup x L
  have hTensor : Nonempty ((S ⊗[P] B) ≃ₐ[S] H) :=
    actual_original_first_prebase_variable_native_tensor
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer hEtale pivot
  let E : (S ⊗[P] B) ≃ₐ[S] H := Classical.choice hTensor
  let b : P ≃ₐ[k] B := TauCeti.coordinateBlowupEquiv (R := k)
    (Set.univ : Set (Option (Fin 2))) (some pivot) L
  have hsub : b.toRingHom.comp sub = algebraMap P B := by
    apply RingHom.ext
    intro z
    exact TauCeti.coordinateBlowupEquiv_subst (R := k)
      (Set.univ : Set (Option (Fin 2))) (some pivot) L z
  have hf : (algebraMap P S).Etale := by
    change (originalFirstPrebaseCoordinateCoeff coord).Etale
    exact actual_original_first_prebase_coordinate_etale coord hEtale
  change FixedTensorCoordinateChart (algebraMap P S) (algebraMap S H) sub
  exact fixedTensorCoordinateChartOfEquiv E b.toRingEquiv sub hsub hf

theorem actual_original_first_prebase_axis_bundle_proj_leg
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (pivot : Fin 2) :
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
    Proj.awayι G (reesAlgebra.monomialDegreeOne hX)
        (reesAlgebra.monomialDegreeOne_mem_grade hX) (by decide : 0 < (1 : ℕ)) ≫
      Proj.toSpecCoeff (R := S) G = Spec.map (CommRingCat.ofHom c) := by
  intro P S F x xS K hx he hX G H c
  exact Proj.awayι_toSpecCoeff (R := S) G
    (reesAlgebra.monomialDegreeOne_mem_grade hX) (by decide : 0 < (1 : ℕ))

end
end BiranII.OriginalFirstPrebaseActualAxisChartBundle
