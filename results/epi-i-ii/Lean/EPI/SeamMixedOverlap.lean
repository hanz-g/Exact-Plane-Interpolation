import EPI.SeamMixedUniversal

/-! The ambient overlap condition is exactly equality or reciprocal change of the affine parameter. -/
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
open EPI.Incidence.Coble.ParameterOpen
variable {U W : ParameterOpen.Window e F} {G₀ : Piece K}
variable {Q' : Quartics (point e)} {x₁ x₂ : Ambient A}

def Transition (i k : Fin 2) (a b : A) : Prop := if i = k then a = b else a*b = 1

theorem transition (i k : Fin 2) (a b : A) :
    Proportional (PlaneBlowup.ray i a) (PlaneBlowup.ray k b) ↔ Transition i k a b := by
  rw [proportional_iff (ray_coprime _ _) (ray_coprime _ _)]
  fin_cases i <;> fin_cases k <;> simp [PlaneBlowup.ray,Transition,eq_comm]

theorem Transition.trans {l : Fin 2} (t : Transition i k a b) (r : Transition k l b c) :
    Transition i l a c :=
  (transition ..).mp (((transition ..).mpr t).trans ((transition ..).mpr r))

theorem overlap [CharZero K]
    (l : Agrees x₁ (imageOf e (PlaneBlowup.ray i a)))
    (r : Agrees x₂ (imageOf e (PlaneBlowup.ray k b))) :
    Agrees x₁ x₂ ↔ Transition i k a b := by
  rw [← transition,← agrees_iff e (ray_coprime _ _) (ray_coprime _ _)]
  exact ⟨fun h => l.symm.trans (h.trans r),fun h => l.trans (h.trans r.symm)⟩

theorem source_overlap [CharZero K] [IsAlgClosed K]
    (φ : Param (U.piece Q i) →ₐ[K] A) (ψ : Param (W.piece Q' k) →ₐ[K] A) :
    Agrees (pointOf e U.index (φ.comp (ParameterOpen.push _)))
      (pointOf e W.index (ψ.comp (ParameterOpen.push _))) ↔
    Transition i k (φ (ParameterOpen.value _)) (ψ (ParameterOpen.value _)) :=
  overlap (arbitrary U Q i φ) (arbitrary W Q' k ψ)

theorem target_overlap [CharZero K] [IsAlgClosed K]
    (φ : Surface (U.piece Q i) →ₐ[K] A) (ψ : Surface (W.piece Q' k) →ₐ[K] A) :
    Agrees (pointOf e U.index (φ.comp (ParameterOpen.project _)))
      (pointOf e W.index (ψ.comp (ParameterOpen.project _))) ↔
    Transition i k (φ (ParameterOpen.coordinate _)) (ψ (ParameterOpen.coordinate _)) :=
  overlap (on_surface U Q i φ) (on_surface W Q' k ψ)
end
end EPI.Incidence.Coble.MixedInverse
