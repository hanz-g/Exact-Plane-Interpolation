import EPI.FastContactsLineFamily

/-! The nine old exceptional components in the actual power-series family. The same expression specializes to the radial coefficient times the old line. -/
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

def oldCurve (v : Ten → L × L) (q : Bin L) (j : Ten) (i : Fin 2) :=
  strict (v j) i 21 q

set_option maxRecDepth 6100 in
theorem old_family (e : FieldOfDefinition →+* K)
    (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) (n : j ≠ 0) (i : Fin 2) :
    ∃ t, Realizes t (strict (site (point e) j) i 2 (affine F))
      (oldLayer (site (point e) j) i W)
      (oldCurve (marks (genericMap K) y) (fastForm (genericMap K) y) j i) := by
  let q := generic (genericMap K) y
  have r := p.lifted k (generic_inj K)
  have c := mark_coord r.marked j
  have s : marks (genericMap K) y j = q.sites j := Function.update_of_ne n _ _
  have d := (mem_sections.mp (p.fast_section k (generic_inj K)).1).2 j
  rw [show ordersOf fast j = 21 by simp [ordersOf,fast,systemClass,n],s] at d
  have f : q.sextic ∈ markedIdeal (q.sites j) ^ 2 := (mem_sections.mp r.sextic).2 j
  have b (a : Levels) : q.layers a ∈ markedIdeal (q.sites j) ^ (2*a.val-1) :=
    other_order (r.layer_mem a) n
  refine realize_stack (strict_link c (of_coeff r.special) 2 i) (old_link r.plane i c) ?_
  rw [oldCurve,s]
  exact old_stack d f i b

end
end EPI.Incidence.Coble.FastContacts
