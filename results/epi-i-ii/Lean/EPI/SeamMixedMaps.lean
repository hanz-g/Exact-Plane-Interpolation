import EPI.SeamMixedAgreement

/-! The two descriptions are natural in the coefficient algebra. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.PlaneBlowup
variable {r : Patch} {s : PatchIndex} {z w₀ v₀ : Fin 2 → K} {j₀ : Ten}
variable {ρ : H 2 K →ₐ[K] A} {σ : A →ₐ[K] B}

theorem along {n : ℕ} (σ : A →ₐ[K] B) (u : Fin n → A) (f : H n K) :
    σ (aeval u f) = aeval (σ ∘ u) f := by
  have l : σ.comp (aeval u) = aeval (σ ∘ u) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun l f

theorem plane_map (e : FieldOfDefinition →+* K) (σ : A →ₐ[K] B) (u : Fin 2 → A) :
    σ ∘ plane e u = plane e (σ ∘ u) :=
  funext fun k => along σ u (Image.V (point e) k)

theorem heading_map (e : FieldOfDefinition →+* K) (σ : A →ₐ[K] B) (u : Fin 2 → A) (j : Ten) :
    σ ∘ heading e j u = heading e j (σ ∘ u) :=
  funext fun k => along σ u (NormalBase.numerator e j k)

theorem image_map (e : FieldOfDefinition →+* K) (σ : A →ₐ[K] B) (u : Fin 2 → A) :
    (imageOf e u).map σ.toRingHom = imageOf e (σ ∘ u) := by
  change Ambient.mk (σ ∘ plane e u) (fun j => σ ∘ heading e j u) = _
  simp only [plane_map,heading_map,imageOf]

theorem point_map (e : FieldOfDefinition →+* K) (s : PatchIndex) (σ : A →ₐ[K] B) (ρ : H 2 K →ₐ[K] A) :
    (pointOf e s ρ).map σ.toRingHom = pointOf e s (σ.comp ρ) := rfl

theorem plane_self (e : FieldOfDefinition →+* K) (z : Fin 2 → K) :
    plane e z = Image.atPair (point e) z := by
  funext k
  rw [plane,aeval_eq_eval,eval_V]

theorem heading_self (e : FieldOfDefinition →+* K) (j : Ten) (z : Fin 2 → K) :
    heading e j z = angular e j z := by
  funext k
  rw [heading,aeval_eq_eval,eval_direction]

theorem ray_map (σ : A →ₐ[K] B) (i : Fin 2) (a : A) :
    σ ∘ PlaneBlowup.ray i a = PlaneBlowup.ray i (σ a) := by
  funext k
  by_cases d : k = i <;> simp [PlaneBlowup.ray,d]
end
end EPI.Incidence.Coble.MixedInverse
