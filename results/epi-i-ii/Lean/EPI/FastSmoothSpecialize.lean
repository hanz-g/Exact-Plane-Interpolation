import EPI.FastSmoothOldStack
import EPI.FastSmoothNewStack
import EPI.FastSmoothLink

/-! The entire telescoped row specializes, not just its vanishing jet. Decode the two lists of bounded input data from a common integral representative. -/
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

theorem rows_link (l : Smoothing.Specializes π s₀ s₁) (a : Bounded s₀)
    (b : Bounded s₁) (d : Related π 0 h) (r : Levels) :
    Linked π (s₀.rows 0 r) (s₁.rows h r) := by
  obtain ⟨u,r₁,r₂⟩ := d
  choose y t v using l.inputs
  have t₁ : (decode y).map π.special = s₀ := by
    rw [decode_map,show π.special ∘ y = encode s₀ from funext t,a.recover]
  have t₂ : (decode y).map π.generic = s₁ := by
    rw [decode_map,show π.generic ∘ y = encode s₁ from funext v,b.recover]
  refine ⟨(decode y).rows u r,?_,?_⟩
  · have g := congrFun (rows_map π.special (decode y) u) r
    rwa [t₁,r₁] at g
  have g := congrFun (rows_map π.generic (decode y) u) r
  rwa [t₂,r₂] at g

theorem old_link (l : ∀ i, Coeff π (w₁ i) (w₂ i)) (i : Fin 2)
    (p₀ : At π (markCoordinate p) (markCoordinate p')) (j : Levels) :
    Linked π (oldLayer p i w₁ j) (oldLayer p' i w₂ j) := by
  rw [oldLayer,oldLayer]
  split
  · exact (link_X _ _).mul (link_blow p₀ (of_coeff (l _)) i)
  exact strict_link p₀ (of_coeff (l _)) _ i

theorem first_link (t₁ : Deformation π) (i : Fin 2) (j : Levels) :
    Linked π (firstLayer i (fixedRows (affine t₁.F) (direction t₁.v (affine t₁.F))
      t₁.w t₁.g) j) (firstLayer i (t₁.data.rows t₁.h) j) := by
  have b := rows_link t₁.initial t₁.center.bound t₁.bounded t₁.lifted.parameter j
  rw [center_rows] at b
  exact strict_link (link_zero _) b (1+2*j.val) i

end
end EPI.Incidence.Coble.FastSmooth
