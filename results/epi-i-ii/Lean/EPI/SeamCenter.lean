import EPI.SeamRepresent

/-! At the marked sextic the twelve plane-jet equations cut out exactly the earlier matched solutions. There are no other truncated multipliers. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

theorem center_iff [CharZero K] (e : FieldOfDefinition →+* K)
    (h : Nodal (point e) j) (u : Aligned (point e) f) :
    (Stack (point e) w ∧ ∃! g, Jets j f w g) ↔ ∃ r, Seed (point e) w r := by
  constructor
  · rintro ⟨s,g,t,_⟩
    obtain ⟨r,b,d⟩ := s.traces h u t
    have a := s.base h u t
    have l : r 0 = old (point e) 1 0 := by
      have y := b 0
      rw [a] at y
      exact y.unique (first _)
    refine ⟨r,a,b,d,?_⟩
    rw [← l]
    exact (jet_criterion e h b d u).mpr ((jet_auxiliary h).mp (h.orders t))
  rintro ⟨r,t⟩
  have l := t.bridge.2.2
  rw [leading] at l
  refine ⟨t.stack,(jet_criterion e h t.plane t.hom u).mp ?_⟩
  rw [l]
  exact t.bridge

theorem center_exists [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) :
    ∃ (U : Fin 2 → K) (w : Levels → R K),
      Aligned (point e) (direction U (affine F)) ∧ Stack (point e) w ∧
      ∃! G, Jets (affine F) (direction U (affine F)) w G := by
  obtain ⟨U,a⟩ := align e z
  obtain ⟨w,r,t⟩ := seed e
  exact ⟨U,w,a,(center_iff e (node e z) a).mpr ⟨r,t⟩⟩

theorem plane_difference [CharZero K] (l : Planar (point e) n f p) (t : Planar (point e) n g p)
    (z : Equation (point e) F) : affine F ∣ f-g := by
  obtain ⟨_,P,b,rfl,k⟩ := l
  obtain ⟨_,Q,d,rfl,h⟩ := t
  rw [← map_sub]
  apply map_dvd affine
  apply (z.criterion (opens e) (point_solves e) _).mp
  rw [map_sub,sub_eq_zero]
  exact mul_left_cancel₀ (finite_ne _) (k.trans h.symm)

theorem Seed.kernel [CharZero K] {w' r' : Levels → R K}
    (l : Seed (point e) w r) (t : Seed (point e) w' r')
    (z : Equation (point e) F) (i : Levels) : affine F ∣ w i - w' i := by
  have a := l.same t
  subst r'
  exact plane_difference (l.plane i) (t.plane i) z

end
end EPI.Incidence.Coble.Seam
