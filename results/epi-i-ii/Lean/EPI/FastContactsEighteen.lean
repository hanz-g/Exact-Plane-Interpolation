import EPI.FastContactsRays

/-! Precisely two thickness-one contacts over each old mark. The labels are those of the normalization, not a choice of local ordering. -/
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

theorem old_on_cone [CharZero K] [IsAlgClosed K] (l : Equation (point e) F)
    (b : Represents (oldVector e r b₀) i z) :
    eval z (strict (site (point e) (indexOf r)) i 2 (affine F)) = 0 := by
  have h : affine F ∈ markedIdeal (site (point e) (indexOf r)) ^ 2 :=
    ((affine_sextic e l).1.order _).1
  exact b.cone h ((divides e r b₀).tangent l h (Cusp.prime (point e) (r,b₀)).ne_zero
    (vanish_self (Cusp.spot (point e) (r,b₀))) (chart_at e (r,b₀)))

theorem old_contact [CharZero K] [IsAlgClosed K] (l : Equation (point e) F)
    (s : Seed (point e) W R₀) (r : Fin 9) (i : Fin 2) (z : Fin 2 → K) :
    (z 0 = 0 ∧ Contact z (strict (site (point e) (indexOf r)) i 2 (affine F))
      (oldLayer (site (point e) (indexOf r)) i W 0)) ↔
    ∃! b, Represents (oldVector e r b) i z := by
  constructor
  · rintro ⟨p,t⟩
    have u := t.on_base
    have h : affine F ∈ markedIdeal (site (point e) (indexOf r)) ^ 2 :=
      ((affine_sextic e l).1.order _).1
    rw [exceptional_value i h p] at u
    obtain ⟨b,Y,c,n,d,k⟩ := old_directions e l r (ray_ne _ _) u
    rw [numerator_unique d] at k
    have q : Represents (oldVector e r b) i z := ⟨p,c,n,k⟩
    exact ⟨b,q,fun _ a => represented_unique (old_separated e r) a q⟩
  rintro ⟨b,p,_⟩
  have q := old_on_cone l p
  have y : eval z (oldLayer (site (point e) (indexOf r)) i W 0) = 0 := by
    simp [oldLayer,p.1]
  exact ⟨p.1,q,y,independent_iff.mpr
    ((old_regular e s l _ (index_ne r) i z p.1).transverse q y)⟩

end
end EPI.Incidence.Coble.FastContacts
