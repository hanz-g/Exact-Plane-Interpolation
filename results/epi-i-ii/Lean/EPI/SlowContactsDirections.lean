import EPI.SlowContactsSameBase

/-! The slow exceptional contacts are the two endpoints of the normalized sextic. The second row of their Jacobian is the radial coordinate. -/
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

def endVector (x : Point K) : Bool → Fin 2 → K
  | false => ![16,1]
  | true => ![x 4,0]

theorem separated (o : Marked.Open x₀) :
    wedge (endVector x₀ false) (endVector x₀ true) ≠ 0 := by
  simpa [wedge,endVector] using (show x₀ 4 ≠ 0 from o.top)

theorem endpoint_exists (o : Marked.Open x₀) (b : Bool) :
    ∃ i z, Represents (endVector x₀ b) i z :=
  ray_cover (vector_nonzero (separated o) b)

theorem end_on_cone (n : Nodal x₀ f) (b : Bool) :
    eval (endVector x₀ b) (top 2 (shift (0,0) f)) = 0 := by
  have h := endpoints_zero n.chart n.order.1 (by rw [n.vanishes];exact Along.zero _)
  rw [unshift]
  cases b
  · exact h.1
  · exact h.2

theorem both_ends [CharZero K] [IsAlgClosed K] (l : Equation (point e) F) (i : Fin 2)
    (z : Fin 2 → K) :
    NodeLocal.Contact z (strict (0,0) i 2 (affine F)) (X 0) ↔
      ∃! b, Represents (endVector (point e) b) i z := by
  have n := Seam.node e l
  constructor
  · intro p
    have h : z 0 = 0 := by simpa using p.on_lead
    have d := p.on_base
    rw [first_cone n h] at d
    have u : ∃ b, Represents (endVector (point e) b) i z := by
      rcases at_origin_directions n (ray_ne _ _) d with a|a
      · exact ⟨false,h,a⟩
      · exact ⟨true,h,a⟩
    obtain ⟨b,v⟩ := u
    exact ⟨b,v,fun _ r => represented_unique (separated (opens e)) r v⟩
  rintro ⟨b,d,_⟩
  have v := d.cone n.order.1 (end_on_cone n b)
  have r := nondeg_of_split (split_polar e l 0)
  rw [first_site] at r
  refine ⟨v,by rw [eval_X,d.1],?_⟩
  simpa [Independent,detRows,rowAt] using angular n.order.1 r d.1 v

end
end EPI.Incidence.Coble.SlowContacts
