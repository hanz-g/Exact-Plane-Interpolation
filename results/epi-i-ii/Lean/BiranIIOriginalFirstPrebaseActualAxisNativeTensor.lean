import BiranIIOriginalFirstPrebaseCoordinateCenter
import BiranIIOriginalFirstPrebaseCoordinateAxisTensor
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! Actual original first variable standard Rees ring over A[τ] is the
literal tensor extension of its polynomial coordinate chart. This leaf
retains the same hX, exact J and affine origin kernel. -/
namespace BiranII.OriginalFirstPrebaseActualAxisNativeTensor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstPrebaseCoordinateCoeff
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

open scoped TensorProduct

private def original_chart_affine_center_transport {S : Type u} [CommRing S]
    {J₀ J : Ideal S} (x : S) (h : J₀ = J) :
    J₀.affineBlowup x (Localization.Away x) ≃ₐ[S] J.affineBlowup x (Localization.Away x) := by
  subst J
  exact AlgEquiv.refl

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


open BiranII.OriginalFirstPrebaseCoordinateCenter BiranII.OriginalFirstPrebaseCoordinateAxisTensor

theorem actual_original_first_prebase_variable_native_tensor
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
    let _ : Algebra P S := F.toAlgebra
    let B := K.affineBlowup x (Localization.Away x)
    Nonempty ((S ⊗[P] B) ≃ₐ[S] H) := by
  intro P S F x xS K hx he hX G H aPS B
  let _ : Algebra P S := aPS
  let T := Localization.Away xS
  let H₀ := (K.map F).affineBlowup xS T
  let H₁ := Ideal.affineBlowup J xS T
  have hNative : Nonempty ((S ⊗[P] B) ≃ₐ[S] H₀) := by
    obtain ⟨e, _⟩ := actual_original_first_prebase_coordinate_axis_tensor coord hEtale pivot
    exact ⟨e⟩
  let e₀ := Classical.choice hNative
  let e₁ : H₀ ≃ₐ[S] H₁ := original_chart_affine_center_transport (S := S) xS he
  let e₂ : H ≃ₐ[S] H₁ := reesAlgebra.awayEquivAffineBlowup T hX
  exact ⟨e₀.trans (e₁.trans e₂.symm)⟩

end
end BiranII.OriginalFirstPrebaseActualAxisNativeTensor
