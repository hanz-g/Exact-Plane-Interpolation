import EPI.SlowContactsRuling

/-! The slow special equation defines a section on the normal bundle, with two and only two poles on the first exceptional divisor. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

open FastCurve
variable {s : Bin (Geometric K)} {b₀ b₁ : Bool} {i' : Fin 2}

variable {old moved : Ten → L × L} {j' q' s' : Bin L} {c h : L} {Z : Fin 2 → L}

variable {O : Ten → Geometric K × Geometric K} {U : Fin 2 → Geometric K}
variable {J' Q' : Bin (Geometric K)} {c' : Geometric K}

variable {D : Atlas T s}

def SectionAt (L₀ : Expansion K 1) (z : Fin 2 → K) :=
  let Y := fiberAt z (layers L₀)
  let w := poleVector L₀ z
  w ≠ 0 ∧ atPair (w 0) (w 1) Y = 0 ∧ SimpleFinite Y ∧
    (∀ u : Fin 2 → K, atPair (u 0) (u 1) Y = 0 ↔ Parallel u w) ∧
    (atPair 1 0 Y = 0 ↔ w 1 = 0)

theorem live.section (h : live L₀ z) : SectionAt L₀ z := by
  refine ⟨h.reduced.1,(ratio _ _ _).2 (fun i j => mul_comm _ _),
    h.reduced.2,fun u => ratio u L₀ z,?_⟩
  rw [fiber_lead]
  exact Iff.rfl

theorem Matches.regular (t : Matches S 1 q₁ L₀) (z : Fin 2 → K) :
    SectionAt L₀ z ∧ (poleVector L₀ z) 1 = 1 := by
  have h : eval z (layers L₀ 0) = 1 := by
    rw [layers,Function.comp_apply,t.leading,map_one]
  exact ⟨live.section (.inl (h ▸ one_ne_zero)),h⟩

theorem Atlas.section [CharZero K] [IsAlgClosed K] (D : Atlas T s) (i : Fin 2) (z : Fin 2 → K)
    (p : eval z (central (D.first i)) = 0) :
    SectionAt (D.first i) z ∧ ((poleVector (D.first i) z) 1 = 0 ↔
      ∃! b, Represents (endVector (point e) b) i z) := by
  constructor
  · apply live.section
    by_cases d : eval z (layers (D.first i) 0) = 0
    · exact .inr (D.coefficient ⟨p,d⟩)
    exact .inl d
  rw [← D.first_contact]
  exact ⟨fun h => D.transverse ⟨p,h⟩,fun h => h.on_lead⟩

end
end EPI.Incidence.Coble.SlowContacts
