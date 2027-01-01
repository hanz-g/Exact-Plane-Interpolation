import EPI.FastContactsEighteen

/-! The two charts at the moving first mark have no further fast contact on the exceptional curve. Their integral expansion uses the translated and corrected rows. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

def firstCurve (v : Ten → L × L) (q : Bin L) (i : Fin 2) :=
  strict (v 0) i 23 q

def recentered (F : H 3 K) (u : Fin 2 → K) (W G : Levels → Bin K) :=
  fixedRows (affine F) (direction u (affine F)) W G

theorem no_first [CharZero K] [IsAlgClosed K] (l : Equation (point e) F)
    (k : Center (point e) (affine F) u W G₀) (h : z 0 = 0)
    (s : eval z (strict (0,0) i 2 (affine F)) = 0) :
    eval z (firstLayer i (recentered F u W G₀) 0) ≠ 0 := by
  rw [recentered,first_lead k.jets k.line,(ray_diff i 0 z 0).1]
  rw [first_cone (Seam.node e l) h] at s
  exact origin_avoids_line (Seam.node e l) (ray_ne _ _) s

set_option maxRecDepth 6100 in
theorem first_family (e : FieldOfDefinition →+* K)
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) (i : Fin 2) :
    ∃ t, Realizes t (strict (0,0) i 2 (affine F))
      (firstLayer i (recentered F u W G₀))
      (firstCurve (marks (genericMap K) y) (fastForm (genericMap K) y) i) := by
  let q := generic (genericMap K) y
  let h := genericMap K PowerSeries.X
  have r := p.lifted k (generic_inj K)
  have b : Smoothing.Bounded q := decode_bound _
  have a := p.specializes k.bound (generic_inj K)
  have w (j : Levels) : Linked (standard K) (firstLayer i (recentered F u W G₀) j)
      (firstLayer i (q.rows h) j) := by
    have u' := rows_link a k.bound b r.parameter j
    rw [center_rows] at u'
    exact strict_link (link_zero _) u' _ i
  refine realize_stack (strict_link (link_zero _) (of_coeff r.special) 2 i) w ?_
  have d : q.sextic ∈ markedIdeal (0,0) ^ 2 := by
    rw [← r.first]
    exact (mem_sections.mp r.sextic).2 0
  have t : fastForm (genericMap K) y ∈ markedIdeal (marks (genericMap K) y 0) ^ 23 :=
    (mem_sections.mp (p.fast_section k (generic_inj K)).1).2 0
  have c : marks (genericMap K) y 0 = move h q.velocity := Function.update_self ..
  rw [firstCurve,c,rows_eq]
  rw [c] at t
  exact first_stack t d i r.displacement r.local_eq

end
end EPI.Incidence.Coble.FastContacts
