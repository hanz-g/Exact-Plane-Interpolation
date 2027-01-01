import EPI.FastContactsAtlas

/-! Coordinates of the two exceptional contacts over each old mark. Dividing out the branch factor is unambiguous, and it gives the original branch velocity. -/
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

def numerator (e : FieldOfDefinition →+* K) (r : Fin 9) (b : Bool) :=
  (site_factors e r b).choose

theorem divides (e : FieldOfDefinition →+* K) (r : Fin 9) (b : Bool) :
    Factors (point e) (site (point e) (indexOf r)) (Cusp.linear (point e) (r,b))
      (numerator e r b) := (site_factors e r b).choose_spec

theorem numerator_unique
    (l : Factors (point e) (site (point e) (indexOf r)) (Cusp.linear (point e) (r,b₀)) Y) :
    Y = numerator e r b₀ := by
  funext k
  exact mul_left_cancel₀ (Cusp.prime (point e) (r,b₀)).ne_zero
    ((l k).symm.trans (divides e r b₀ k))

def oldVector (e : FieldOfDefinition →+* K) (r : Fin 9) (b : Bool) :=
  branchRay (numerator e r b) (Cusp.spot (point e) (r,b))

theorem old_separated [CharZero K] (e : FieldOfDefinition →+* K) (r : Fin 9) :
    wedge (oldVector e r false) (oldVector e r true) ≠ 0 :=
  independent_rays e r (divides e r)

theorem vector_nonzero {V : Bool → Fin 2 → K} (s : wedge (V false) (V true) ≠ 0)
    (b : Bool) : V b ≠ 0 := by
  cases b <;> intro d <;> apply s <;> simp [d,wedge]

theorem represented_unique {V : Bool → Fin 2 → K} (s : wedge (V false) (V true) ≠ 0)
    (p : Represents (V b₀) i z) (q : Represents (V b₁) i z) : b₀ = b₁ := by
  cases b₀ <;> cases b₁
  · rfl
  · exact (s (p.same q)).elim
  · exact (s (q.same p)).elim
  · rfl

theorem old_covers [CharZero K] (e : FieldOfDefinition →+* K) (r : Fin 9) (b : Bool) :
    ∃ i z, Represents (oldVector e r b) i z :=
  ray_cover (vector_nonzero (old_separated e r) b)

end
end EPI.Incidence.Coble.FastContacts
