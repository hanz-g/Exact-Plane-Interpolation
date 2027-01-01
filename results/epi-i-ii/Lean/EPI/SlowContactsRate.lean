import EPI.SlowContactsPencil

/-! The pencil coefficient is second order in the original parameter. Dividing once still gives zero residue, without any value-group hypothesis. -/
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

theorem second_order (p : ValuedArc.Pencil π e F old moved j' q' c)
    (r : At π u Z) (m : moved 0 = move h Z) (o : old 0 = (0,0))
    (l : Related π 0 h) (n : h ≠ 0) : Related π 0 (c/h) := by
  obtain ⟨q,d,k⟩ := p.perturbation
  have a : j' ∈ markedIdeal (0,0) ^ 2 := by
    rw [← o]
    exact (mem_sections.mp p.double).2 0
  have b : eval (markCoordinate (moved 0)) (j' + c • (q'*q')) = 0 :=
    mem_one.mp ((mem_sections.mp p.member).2 0)
  have g := perturb_zero b
  have t := d.val (mark_coord p.after 0)
  have v := scaled_value p.linked.coefficient r a l n
  rw [m,move_coord,show (fun i => h * Z i) = h • Z from rfl] at g t
  have y := (Related.zero π).sub (l.mul (v.mul (t.inv k)))
  have z : eval (h • Z) (q'*q') ≠ 0 := t.ne k
  rw [zero_mul,sub_zero,zero_sub,g] at y
  convert y using 1
  field_simp

theorem displacement_link (a : Related π 0 h) (r : At π u Z)
    (d : Linked π f j') : Linked π (direction u f) (Smoothing.secant h Z j') := by
  obtain ⟨b,w,y⟩ := a
  obtain ⟨g,k,t⟩ := d
  choose X p q using r
  have l : π.special ∘ X = u := funext p
  have e : π.generic ∘ X = Z := funext q
  refine ⟨Smoothing.secant b X g,?_,?_⟩
  · rw [secant_map,w,l,k,secant_zero]
  · rw [secant_map,y,e,t]

end
end EPI.Incidence.Coble.SlowContacts
