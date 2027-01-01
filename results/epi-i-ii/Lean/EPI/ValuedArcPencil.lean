import EPI.ValuedArcScale
import EPI.ValuedArcCone

/-! The coefficient of the cubic square is nonzero and specializes to zero. The only extra input at the first mark is the already established alignment of the two endpoint slopes. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {old moved : Ten → L × L} {s' : R L}

theorem mark_coord {u : Ten → K × K} (t : MarkedPair π u moved) (i : Ten) :
    At π (markCoordinate (u i)) (markCoordinate (moved i)) := by
  intro k
  fin_cases k
  · exact (t i).1
  exact (t i).2

theorem avoids [CharZero K] [IsAlgClosed K] (l : Equation (point e) F)
    (u : Aligned (point e) (direction z (affine F))) (r : At π z Z)
    (m : Coeff π (affine F) j') (d : j' ∈ markedIdeal (0,0) ^ 2)
    (b : Related π 0 h) (k : h ≠ 0) : eval (markCoordinate (move h Z)) j' ≠ 0 := by
  have p := (scaled_value m r d b k).ne (escapes (node e l) u (pairs_ne e))
  rw [move_coord]
  intro t
  apply p
  change eval (h • Z) j' = 0 at t
  rw [t,zero_div]

theorem parameter_small (l : Linked π j j') (t : Linked π q q')
    (a : At π (markCoordinate p) (markCoordinate p'))
    (r : eval (markCoordinate p) j = 0) (n : eval (markCoordinate p) q ≠ 0)
    (y : eval (markCoordinate p') (j' + c • q') = 0) : Related π 0 c := by
  have e := perturb_zero y
  have v := (l.val a).mul ((t.val a).inv n)
  rw [r,zero_mul,e,neg_mul,mul_assoc,mul_inv_cancel₀ ((t.val a).ne n),mul_one] at v
  simpa only [sub_zero,zero_sub,neg_neg] using (Related.zero π).sub v

structure Pencil (π : Place A K L) (e : FieldOfDefinition →+* K) (F : H 3 K)
    (old moved : Ten → L × L) (j' q' : R L) (c : L) : Prop where
  equation : Equation (point e) F
  before : MarkedPair π (site (point e)) old
  after : MarkedPair π (site (point e)) moved
  unchanged : SameNine old moved
  double : j' ∈ sections old J
  linked : Linked π (affine F) j'
  cubic : Actual moved nine q'
  perturbation : ∃ q : R K, Linked π q (q'*q') ∧ away (site (point e)) q
  small : Related π 0 c
  nonzero : c ≠ 0
  member : j' + c • (q'*q') ∈ sections moved slow
  not_zero : j' + c • (q'*q') ≠ 0

theorem Pencil.limit (t : Pencil π e F old moved j' q' c) :
    Linked π (affine F) (j' + c • (q'*q')) := by
  obtain ⟨q,m,_⟩ := t.perturbation
  have u := of_coeff (Coeff.constant t.small)
  have z := t.linked.add (u.mul m)
  rw [map_zero,zero_mul,add_zero,← smul_eq_C_mul] at z
  exact z

end
end EPI.Incidence.Coble.ValuedArc
