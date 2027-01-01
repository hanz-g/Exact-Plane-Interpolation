import EPI.SeamMixedDirections

/-! Equality in the product of the plane and the ten projective lines on unimodular representatives. -/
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

structure Ambient (A : Type*) where
  base : Fin 3 → A
  dirs : Ten → Fin 2 → A

structure Agrees (x y : Ambient A) : Prop where
  base : Proportional x.base y.base
  dirs : ∀ j, Proportional (x.dirs j) (y.dirs j)

def Ambient.map (x : Ambient A) (σ : A →+* B) : Ambient B :=
  ⟨σ ∘ x.base, fun j => σ ∘ x.dirs j⟩

def imageOf (e : FieldOfDefinition →+* K) (u : Fin 2 → A) : Ambient A :=
  ⟨plane e u,fun j => heading e j u⟩

def pointOf (e : FieldOfDefinition →+* K) (s : PatchIndex) (ρ : H 2 K →ₐ[K] A) : Ambient A :=
  ⟨ρ ∘ anchor e s,fun j => ρ ∘ bearing e s j⟩

theorem agrees_iff [CharZero K] (e : FieldOfDefinition →+* K)
    (h : IsCoprime (u 0) (u 1)) (k : IsCoprime (v 0) (v 1)) :
    Agrees (imageOf e u) (imageOf e v) ↔ Proportional u v := by
  rw [← faithful e h k]
  exact ⟨fun t => ⟨t.base,t.dirs⟩,fun t => ⟨t.1,t.2⟩⟩

variable {x₁ x₂ x₃ : Ambient A}

theorem Agrees.refl (x : Ambient A) : Agrees x x :=
  ⟨Proportional.refl _,fun _ => Proportional.refl _⟩

theorem Agrees.symm (t : Agrees x₁ x₂) : Agrees x₂ x₁ :=
  ⟨t.base.symm,fun j => (t.dirs j).symm⟩

theorem Agrees.trans (s : Agrees x₁ x₂) (t : Agrees x₂ x₃) : Agrees x₁ x₃ :=
  ⟨s.base.trans t.base,fun j => (s.dirs j).trans (t.dirs j)⟩

theorem Agrees.map (t : Agrees x₁ x₂) (σ : A →+* B) : Agrees (x₁.map σ) (x₂.map σ) :=
  ⟨t.base.map _,fun j => (t.dirs j).map _⟩
end
end EPI.Incidence.Coble.MixedInverse
