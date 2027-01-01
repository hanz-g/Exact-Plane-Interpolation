import EPI.FastCurveLimitsOfRows

/-! A class specializing to X^δ j^n has to lose at least n−2δ of the old multiplicities. Equality forces the full weight n. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable [CharZero K] [IsAlgClosed K]

theorem Setup.constraints (u : Setup arc e F v' j' f f')
    (r : Shape a n δ S) (g : p' ∈ sections v' a)
    (h : Coeff π ((X 0)^δ * affine F ^ n) p') :
    n ≤ S.card + 2*δ ∧ (S.card + 2*δ = n →
      ∃ (W : Fin (n+1) → R K) (Z : Fin (n+1) → R K),
        W 0 = X 0 ^ δ ∧ Ends (point e) f W (2*n+δ) ∧
        ∀ i, Trace (point e) S δ i.val (W i) (Z i)) := by
  obtain ⟨k,m,rfl,W,W',b,t⟩ := u.expose r g h
  have y := u.ends r b g
  obtain ⟨Z,l⟩ := u.traces r b g
  have v := count e u.aligned y l t
  refine ⟨by omega, fun p => ?_⟩
  obtain rfl : k = 0 := by omega
  rw [zero_add] at h y ⊢
  simp only [zero_add] at l
  exact ⟨W,Z,b.leading u.specializes (affine_sextic e u.equation).1.nz u.parameter h,y,l⟩

omit [IsAlgClosed K] in
theorem generated_cut (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (h : Ends (point e) f W (2*m+0))
    (l : ∀ i, Trace (point e) S 0 i.val (W i) (Z i))
    (t : S.card = m) :
    generated (axis K) (conic K) m (polynomial Z) := by
  have c (i : Fin (m+1)) : (Z i).IsHomogeneous (2*m) := by
    simpa only [t,Nat.mul_zero,add_zero] using (l i).1
  refine (inverse_criterion 1 1 (axis_form K) (by rw [axis_value,one_mul]) (poly_hom Z) ?_).mpr ?_
  · intro a b
    simpa only [show 2*m+2*m = 4*m by omega] using changed_degree c a b
  intro a b
  exact divisibility (k:=0) (S:=S) (δ:=0) e u h
    (fun i => by rw [zero_add]; exact l i) a b

end
end EPI.Incidence.Coble.FastCurve
