import EPI.SeamProjectiveNaturality

/-! Two determinant opens of a single chart agree. the seam equations and the change of frame descend functorially. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

theorem Active.map (p : Active e D E x y ρ) (σ : A →+* B) :
    Active e D E x y (σ.comp ρ) :=
  ⟨SplitSections.pull p.pair _,by rw [RingHom.comp_apply,p.center,map_zero],p.same⟩

theorem Change.map (h : Change e D E x y ρ D' E' x' y' ξ α β) (σ : A →+* B) :
    Change e D E x y (σ.comp ρ) D' E' x' y' (σ.comp ξ) (σ α) (σ β) := by
  obtain ⟨k,p,_⟩ := h
  have d := p.map σ
  exact ⟨σ k,d,fun _ s => (s.unique d).2.2⟩

theorem same_chart [CharZero K] (p : Active e D E x y ρ) (q : Active e D E x' y' ρ) :
    Change e D E x y ρ D E x' y' ρ 1 0 :=
  change p q (fun _ => rfl) isUnit_one (by simp)

theorem same_seam (h : RelatedRows (matrix e D E x y ρ) (matrix e D' E' x' y' ξ) α β k)
    (u : A) : sectionEq (matrix e D' E' x' y' ξ) u 1 0 = 0 ↔
      sectionEq (matrix e D E x y ρ) u 1 0 = 0 := by
  have g := h.section u 1 0
  simp only [sectionEq,mul_one,mul_zero,add_zero] at g ⊢
  rw [← unit_zero h.factor,mul_comm α,g,unit_zero h.scale]
end
end EPI.Incidence.Coble.ProjectiveRows
