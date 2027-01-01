import EPI.SeamSplitBasic

/-! Every closed point of a center open is a genuine geometric point where the common frame has been constructed. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

open SeamAffine
variable {bad : (Fin 2 → K) → Prop} {F G : Bin K}

variable {t : Bin K} {ρ : Bin K →+* A}

theorem basic_const (D : Expansion K 11) (t : Bin K) (c : K) :
    basicMap D t (C c) = algebraMap K (Basic D t) c := by
  rw [IsScalarTower.algebraMap_apply K (CenterRing D) (Basic D t)]
  rfl

theorem basic_point (ψ : Basic D t →ₐ[K] K) :
    ∃ z : Fin 2 → K, ψ.toRingHom.comp (basicMap D t) = eval z ∧
      eval z (residualBase D) = 0 ∧ eval z t ≠ 0 := by
  let z : Fin 2 → K := fun j => ψ (basicMap D t (X j))
  have r : ψ.toRingHom.comp (basicMap D t) = eval z := by
    ext i
    · simp only [RingHom.comp_apply,basic_const,eval_C]
      exact ψ.commutes _
    rw [eval_X]
    rfl
  refine ⟨z,r,?_,?_⟩
  · rw [← r,RingHom.comp_apply,center_zero,map_zero]
  rw [← r,RingHom.comp_apply]
  exact ((basic_unit D t).map ψ).ne_zero

theorem Basis.center (q : Basis e D E bad) (h : Avoids bad t) :
    OnCenter e D E (basicMap D t) := by
  intro ψ
  obtain ⟨z,r,p,u⟩ := basic_point ψ
  obtain ⟨ν,d⟩ := q.located z (fun v => u (h _ v)) p
  exact ⟨z,ν,r,d⟩
end
end EPI.Incidence.Coble.SplitSections
