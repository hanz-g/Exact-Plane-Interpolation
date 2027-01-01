import EPI.SeamCenterMeetIntegral

/-! Injectivity needs only that elements with nonzero residue be units. This also handles complete local rings. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}
theorem local_injective {x y : Fin 2 → A} (l : ∀ x, π x ≠ 0 → IsUnit x)
    (t : Independent z (MvPolynomial.map π F) (MvPolynomial.map π G))
    (p : π ∘ x = z) (q : π ∘ y = z)
    (u : eval y F = eval x F) (v : eval y G = eval x G) : y = x := by
  obtain ⟨D,b⟩ := divided p q F
  obtain ⟨E,c⟩ := divided p q G
  have w : IsUnit (detRows D E) := by
    apply l
    rw [detRows,map_sub,map_mul,map_mul,b.1,b.1,c.1,c.1]
    exact t
  obtain ⟨s,r⟩ := isUnit_iff_exists_inv.mp w
  have m := b.2
  have n := c.2
  rw [u,sub_self] at m
  rw [v,sub_self] at n
  unfold detRows at r
  funext i
  apply sub_eq_zero.mp
  fin_cases i
  · change y 0 - x 0 = 0
    linear_combination -s * E 1 * m + s * D 1 * n - (y 0-x 0)*r
  · change y 1 - x 1 = 0
    linear_combination s * E 0 * m - s * D 0 * n - (y 1-x 1)*r

theorem local_unique [CharZero K] [IsAlgClosed K] (V : Cover Y s)
    (l : ∀ x, π x ≠ 0 → IsUnit x) (h : π.comp φ = PowerSeries.constantCoeff)
    {r t : (Fin 2 → A) × A}
    (a : On (Y.first 1) π φ r) (b : On (V.slow.first 1) π φ r)
    (c : On (Y.first 1) π φ t) (d : On (V.slow.first 1) π φ t) : r = t := by
  have w : r.1 = t.1 := by
    apply local_injective l _ c.1 a.1 (a.zero.trans c.zero.symm) (b.zero.trans d.zero.symm)
    rw [MvPolynomial.map_map,MvPolynomial.map_map,h]
    exact (lifted_contact V).trans
  have g : IsUnit (eval t.1 (MvPolynomial.map φ (Y.first 1).base)) := by
    apply l
    rw [map_value c.1,MvPolynomial.map_map,h]
    exact first_off V
  have j := a.2.2.1
  rw [w] at j
  exact Prod.ext w (g.mul_left_cancel (j.trans c.2.2.1.symm))
end
end EPI.Incidence.Coble.CenterMeet
