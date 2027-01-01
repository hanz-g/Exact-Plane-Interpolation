import BiranIISecondGraphNativeAxisCartesian
import BiranIINativeReesCoordinateTensorNormalized

/-! Read the actual second graph chart axes and scalar with the native
normalization already proved for a fixed coordinate tensor chart. -/
namespace BiranII.SecondGraphNativeAxisNormalized
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.SecondGraphNativeAxisTensor BiranII.NativeReesCoordinateTensorNormalized
open BiranII.OriginalFirstFixedTensorCoordinateBundle BiranII.OriginalFirstNativeReesOverlapRatios
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {K S : Type u} [CommRing K] [CommRing S] [Algebra (Plane K) S]
variable [Module.Flat (Plane K) S]

def secondGraphNativeAxisBundle
    (J : Ideal S) (p : Fin 2) (hJ : (center K).map (algebraMap (Plane K) S) = J)
    (hx : ∀ a : Fin 2, algebraMap (Plane K) S (Xaxis K a) ∈ J)
    (hE : (algebraMap (Plane K) S).Etale) :
    FixedTensorCoordinateChart (algebraMap (Plane K) S)
      (nativeAxisCoeff J p (hx p)) (polynomialAxisSubstitution K p) := by
  let P : Type u := Plane K
  let H : Type u := Away (grade J) (monomialDegreeOne (hx p))
  let c : S →+* H := nativeAxisCoeff J p (hx p)
  let η : P →+* H := nativeAxisTensorRingHom J p hJ (hx p)
  let f : P →+* S := algebraMap P S
  let sub : P →+* P := polynomialAxisSubstitution K p
  have hc : IsPullback (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom η))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom sub)) :=
    native_axis_tensor_spec_cartesian J p hJ (hx p)
  have hf : Etale (Spec.map (CommRingCat.ofHom f)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom f)).mpr hE
  exact ⟨η,hc,MorphismProperty.of_isPullback (P := @Etale) hc hf⟩

theorem actual_native_second_graph_ratio_and_scalar
    (J : Ideal S) (p : Fin 2) (hJ : (center K).map (algebraMap (Plane K) S) = J)
    (hx : ∀ a : Fin 2, algebraMap (Plane K) S (Xaxis K a) ∈ J)
    (hE : (algebraMap (Plane K) S).Etale) :
    let η := nativeAxisTensorRingHom J p hJ (hx p)
    (∀ a : Fin 2, a ≠ p → η (Xaxis K a) = firstNativeReesRatio J (hx p) (hx a)) ∧
    (∀ s : K, η (MvPolynomial.C s) =
      nativeAxisCoeff J p (hx p) (algebraMap (Plane K) S (MvPolynomial.C s))) := by
  intro η
  let d := secondGraphNativeAxisBundle J p hJ hx hE
  exact ⟨fun a ha => native_rees_tensor_coordinate_ratio (algebraMap (Plane K) S) J hx p d a ha,
    fun s => native_rees_tensor_coordinate_scalar (algebraMap (Plane K) S) J hx p d s⟩

end
end BiranII.SecondGraphNativeAxisNormalized
