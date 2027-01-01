import EPI.SeamMixedMaps

/-! The ambient coordinates agree over the whole reduced chart ring. -/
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

theorem ambient [CharZero K] [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A]
    (t : ∀ ψ : A →ₐ[K] K, ∃ z, (ψ.comp ρ).toRingHom = eval z ∧
      (ψ ∘ u) ≠ 0 ∧ ¬ avoid e s z ∧ Match e (ψ ∘ u) s z) :
    Agrees (pointOf e s ρ) (imageOf e u) := by
  constructor
  · apply from_points (K:=K)
    intro ψ
    obtain ⟨z,h,k,_,m⟩ := t ψ
    change (ψ.comp ρ).toRingHom ∘ anchor e s ≠ 0 ∧ ψ ∘ plane e u ≠ 0 ∧
      Parallel ((ψ.comp ρ).toRingHom ∘ anchor e s) (ψ ∘ plane e u)
    rw [h,anchor_eval,plane_map,plane_self]
    exact ⟨proj_ne _ _ _,atPair_ne (opens e) (point_solves e) k,m.plane⟩
  intro j
  apply from_points (K:=K)
  intro ψ
  obtain ⟨z,h,k,g,m⟩ := t ψ
  change (ψ.comp ρ).toRingHom ∘ bearing e s j ≠ 0 ∧ ψ ∘ heading e j u ≠ 0 ∧
    Parallel ((ψ.comp ρ).toRingHom ∘ bearing e s j) (ψ ∘ heading e j u)
  rw [h,heading_map,heading_self]
  exact ⟨bearing_ne j g,angular_free e j k,all_bearings j k m⟩
end
end EPI.Incidence.Coble.MixedInverse
