import TauCeti.RingTheory.TensorProduct.IsDomain
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The coefficient point φ and its k-fixed conjugate σφ factor through the SAME actual reduced
image algebra inside K, namely φ.range, with actual same kernel. Its original finite type
structure and the tensor-domain theorem over algebraically closed k give a connected Noetherian
affine scalar extension. The two literal rational-point evaluation maps after extension are the
product maps with identity on K and the two actual embeddings of the image. No line descent is
assumed here. -/
namespace BiranII.NativeConjugateCoefficientImage
open Algebra TensorProduct
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_conjugate_coefficient_image
    (k A K : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K]
    (φ : A →ₐ[k] K) (σ : K ≃ₐ[k] K) :
    let B := φ.range
    let R := K ⊗[k] B
    Algebra.FiniteType k B ∧ IsDomain B ∧
    Algebra.FiniteType K R ∧ IsNoetherianRing R ∧ IsDomain R ∧
    ConnectedSpace (PrimeSpectrum R) ∧
    RingHom.ker (σ.toAlgHom.comp φ).toRingHom = RingHom.ker φ.toRingHom ∧
    B.val.comp φ.rangeRestrict = φ ∧
    (σ.toAlgHom.comp B.val).comp φ.rangeRestrict = σ.toAlgHom.comp φ ∧
    ∃ u v : R →ₐ[K] K,
      (∀ x : K, u (x ⊗ₜ[k] 1) = x ∧ v (x ⊗ₜ[k] 1) = x) ∧
      (∀ y : B, u (1 ⊗ₜ[k] y) = (y : K) ∧ v (1 ⊗ₜ[k] y) = σ (y : K)) := by
  classical
  intro B R
  let _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let _ : IsDomain B := inferInstanceAs (IsDomain φ.range)
  let _ : Algebra.FiniteType K R := inferInstanceAs (Algebra.FiniteType K (K ⊗[k] B))
  let _ : IsDomain R := inferInstanceAs (IsDomain (K ⊗[k] B))
  have hN : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have hC : ConnectedSpace (PrimeSpectrum R) := inferInstance
  have hKer : RingHom.ker (σ.toAlgHom.comp φ).toRingHom = RingHom.ker φ.toRingHom :=
    RingHom.ker_comp_of_injective φ.toRingHom σ.injective
  have hVal : B.val.comp φ.rangeRestrict = φ := φ.val_comp_rangeRestrict
  have hVal' : (σ.toAlgHom.comp B.val).comp φ.rangeRestrict = σ.toAlgHom.comp φ := by
    rw [AlgHom.comp_assoc,hVal]
  let u : R →ₐ[K] K :=
    Algebra.TensorProduct.productLeftAlgHom (AlgHom.id K K) B.val
  let v : R →ₐ[K] K :=
    Algebra.TensorProduct.productLeftAlgHom (AlgHom.id K K) (σ.toAlgHom.comp B.val)
  refine ⟨inferInstance,inferInstance,inferInstance,hN,inferInstance,hC,hKer,hVal,hVal',u,v,?_,?_⟩
  · intro x
    change x * B.val 1 = x ∧ x * (σ.toAlgHom.comp B.val) 1 = x
    constructor
    · rw [map_one,mul_one]
    · rw [map_one,mul_one]
  · intro y
    change 1 * B.val y = (y : K) ∧ 1 * (σ.toAlgHom.comp B.val) y = σ (y : K)
    exact ⟨one_mul _,one_mul _⟩

end
end BiranII.NativeConjugateCoefficientImage
