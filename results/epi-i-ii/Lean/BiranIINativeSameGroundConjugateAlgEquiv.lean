import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Algebra.Equiv

/-! The actual field isomorphism of the two given generic points over
the same countable ground fixes that ground. This upgrades the exact
RingEquiv supplied by native marked model transport to an AlgEquiv
without reselecting an automorphism. -/
namespace BiranII.NativeSameGroundConjugateAlgEquiv
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_same_ground_conjugate_algEquiv
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {T : Scheme.{u}} (r : T ⟶ Spec (CommRingCat.of k))
    (g₁ g₂ : Spec (CommRingCat.of K) ⟶ T)
    (h₁ : g₁ ≫ r = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (h₂ : g₂ ≫ r = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (e : K ≃+* K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ g₁ = g₂) :
    ∃ σ : K ≃ₐ[k] K, σ.toRingEquiv = e ∧
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ g₁ = g₂ ∧
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K)) =
          Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let aE := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hBase : aE ≫ a = a := by
    calc
      _ = aE ≫ (g₁ ≫ r) := congrArg (fun u => aE ≫ u) h₁.symm
      _ = (aE ≫ g₁) ≫ r := (Category.assoc _ _ _).symm
      _ = g₂ ≫ r := congrArg (fun u => u ≫ r) he
      _ = _ := h₂
  have hRing : CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    exact (Spec.map_comp _ _).trans hBase
  have hComm (x : k) : e (algebraMap k K x) = algebraMap k K x :=
    congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of K => f.hom x) hRing
  let σ : K ≃ₐ[k] K := AlgEquiv.ofCommutes e hComm
  exact ⟨σ,rfl,he,hBase⟩

end
end BiranII.NativeSameGroundConjugateAlgEquiv
