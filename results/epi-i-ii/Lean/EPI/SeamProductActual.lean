import EPI.SeamProductPresentation

/-! The presentations are for the original normal equations on every admissible base open. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

variable [CharZero K]

def display (p : Active e D E x y ρ) :
    Presentation (matrix e D E x y ρ) (ρ.comp C ∘ parameters (point e))
      (MvPolynomial.map ρ (SplitSections.fastForm D)) (MvPolynomial.map ρ (SplitSections.slowForm E)) :=
  present p.pair p.tests (marked_distinct e (ρ.comp C))

theorem actual_fast [Nontrivial A] (p : Active e D E x y ρ)
    (c : ∀ z : A, IsIdempotentElem z → z = 0 ∨ z = 1) (l : IsCoprime a b)
    (v : ModelPoint D (ProjectiveRows.closed ρ) a b) :
    ∃! i, sectionEq (matrix e D E x y ρ) (ρ (C (parameters (point e) i))) a b = 0 := by
  obtain ⟨i,h,g⟩ := single_label p.tests (marked_distinct e (ρ.comp C)) c
    ⟨(a,b),l,(p.fast _ _).mp v⟩
  simp only [NewtonFrame.section_value,sub_eq_zero]
  exact ⟨i,h.trans (mul_comm _ _),fun j w => g j (w.trans (mul_comm _ _))⟩

omit [CharZero K] in
theorem actual_slow (p : Active e D E x y ρ) (l : IsCoprime a b)
    (v : ModelPoint E (ProjectiveRows.closed ρ) a b) :
    ∃! c, Scales c a b (pole (matrix e D E x y ρ)) := by
  have w := slow_unique p.tests l ((p.slow a b).mp v)
  exact slow_repr p.tests.det w.2 w.1

theorem actual_open [IsAlgClosed K] {bad : (Fin 2 → K) → Prop}
    {t : Bin K} (l : SplitSections.Basis e D E bad)
    (r : E.base = D.base) (p : ρ (residualBase D) = 0) (k : Avoids bad t)
    (g : IsUnit (ρ t)) (w : IsUnit (baseDet e D E ρ x y)) :
    Nonempty (Presentation (matrix e D E x y ρ) (ρ.comp C ∘ parameters (point e))
      (MvPolynomial.map ρ (SplitSections.fastForm D)) (MvPolynomial.map ρ (SplitSections.slowForm E))) :=
  ⟨display (ProjectiveRows.active l r p k g w)⟩
end
end EPI.Incidence.Coble.BridgeProduct
