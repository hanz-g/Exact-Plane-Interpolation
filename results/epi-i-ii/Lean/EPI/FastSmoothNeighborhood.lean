import EPI.FastSmoothSpecialize

/-! The old and moved-point chart identities reduce both neighborhoods to tests on the central fiber. These tests include the generic points reducing to the exceptional divisor. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}

def OldTest (p : K × K) (j : R K) (w : Levels → R K) :=
  ∀ (i : Fin 2) (z : Fin 2 → K), z 0 = 0 →
    RegularAt z (strict p i 2 j) (oldLayer p i w)

def FirstTest (j : R K) (w : Levels → R K) :=
  ∀ (i : Fin 2) (z : Fin 2 → K), z 0 = 0 →
    RegularAt z (strict (0,0) i 2 j) (firstLayer i w)

set_option maxRecDepth 6000 in
theorem Deformation.others (t : Deformation π) (k : Ten) (a : k ≠ 0)
    (o : t.fastCurve ∈ markedIdeal (t.marks k) ^ ordersOf fast k)
    (l : OldTest (site (point t.e) k) (affine t.F) t.w) :
    Near π (t.marks k) (ordersOf fast k) t.fastCurve := by
  have v : t.marks k = t.data.sites k := Function.update_of_ne a _ _
  have n : ordersOf fast k = 21 := by simp [ordersOf,fast,systemClass,a]
  rw [n,v] at o ⊢
  have c := mark_coord t.lifted.marked k
  have f : t.data.sextic ∈ markedIdeal (t.data.sites k) ^ 2 :=
    (mem_sections.mp t.lifted.sextic).2 k
  have r (i : Levels) : t.data.layers i ∈ markedIdeal (t.data.sites k) ^ (2*i.val-1) :=
    other_order (t.lifted.layer_mem i) a
  intro i z w b y
  rw [fastCurve,old_stack o f i r]
  exact (l i z b).smooth ⟨y,strict_link c (of_coeff t.lifted.special) 2 i,
    old_link t.lifted.plane i c⟩ t.valuation t.nz t.lifted.parameter (by decide)

set_option maxRecDepth 6000 in
theorem Deformation.first (t : Deformation π)
    (o : t.fastCurve ∈ markedIdeal (t.marks 0) ^ ordersOf fast 0)
    (l : FirstTest (affine t.F) (fixedRows (affine t.F) (direction t.v (affine t.F)) t.w t.g)) :
    Near π (t.marks 0) (ordersOf fast 0) t.fastCurve := by
  have v : t.marks 0 = move t.h t.data.velocity := Function.update_self ..
  have n : ordersOf fast 0 = 23 := rfl
  rw [n,v] at o ⊢
  have f : t.data.sextic ∈ markedIdeal (0,0) ^ 2 := by
    rw [← t.lifted.first]
    exact (mem_sections.mp t.lifted.sextic).2 0
  intro i z w b y
  rw [fastCurve,first_stack o f i t.lifted.displacement t.lifted.local_eq,← rows_eq]
  exact (l i z b).smooth ⟨y,strict_link (link_zero _) (of_coeff t.lifted.special) 2 i,
    first_link t i⟩ t.valuation t.nz t.lifted.parameter (by decide)

end
end EPI.Incidence.Coble.FastSmooth
