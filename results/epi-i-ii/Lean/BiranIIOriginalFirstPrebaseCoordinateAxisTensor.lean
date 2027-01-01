import BiranIIOriginalFirstPrebaseCoordinateCoeff
import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates

/-! Flat extension of the coordinate blowup actual ring map. Carries each
native fraction, including the original τT/(xT), to its precise polynomial
model factor. The following chart glue uses the same J identification. -/
namespace BiranII.OriginalFirstPrebaseCoordinateAxisTensor
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalFirstPrebaseCoordinateCoeff
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

theorem actual_original_first_prebase_coordinate_axis_tensor
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial A
    let _ : Algebra P S := (originalFirstPrebaseCoordinateCoeff coord).toAlgebra
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let x : P := MvPolynomial.X (some pivot)
    let xS : S := algebraMap P S x
    let L := Localization.Away x
    let T := Localization.Away xS
    let B := K.affineBlowup x L
    let J := K.map (algebraMap P S)
    let H := J.affineBlowup xS T
    ∃ e : (S ⊗[P] B) ≃ₐ[S] H,
      ∀ a : Option (Fin 2),
        let ha : (MvPolynomial.X a : P) ∈ K := Ideal.subset_span ⟨a, Set.mem_univ _, rfl⟩
        let hb : algebraMap P S (MvPolynomial.X a) ∈ J :=
          Ideal.mem_map_of_mem (algebraMap P S) ha
        e.symm (⟨TauCeti.Localization.divBy (algebraMap P S (MvPolynomial.X a)) xS,
          Ideal.divBy_mem_affineBlowup hb⟩ : H) =
            (1 : S) ⊗ₜ[P] (⟨TauCeti.Localization.divBy (MvPolynomial.X a) x,
              Ideal.divBy_mem_affineBlowup ha⟩ : B) := by
  intro P S aPS K x xS L T B J H
  let _ : Algebra P S := aPS
  let _ : IsScalarTower P S T := inferInstanceAs (IsScalarTower P S (Localization.Away xS))
  let _ : IsLocalization.Away (algebraMap P S x) T :=
    inferInstanceAs (IsLocalization.Away xS (Localization.Away xS))
  have hf : (algebraMap P S).Flat := by
    change (originalFirstPrebaseCoordinateCoeff coord).Flat
    exact (RingHom.Etale.iff_flat_and_formallyUnramified.mp
      (actual_original_first_prebase_coordinate_etale coord hEtale)).1
  let _ : Module.Flat P S := RingHom.flat_algebraMap_iff.mp hf
  have hreg : IsLeftRegular (algebraMap S (S ⊗[P] B) (algebraMap P S x)) :=
    Ideal.isLeftRegular_algebraMap_tensorProduct_affineBlowup (A := S) (S := L) K x
  let e : (S ⊗[P] B) ≃ₐ[S] H :=
    Ideal.affineBlowupTensorEquiv (A := S) (S := L) (T := T) K x hreg
  refine ⟨e, ?_⟩
  intro a ha hb
  exact Ideal.affineBlowupTensorEquiv_symm_divBy (A := S) (S := L) (T := T) K x hreg ha

end
end BiranII.OriginalFirstPrebaseCoordinateAxisTensor
