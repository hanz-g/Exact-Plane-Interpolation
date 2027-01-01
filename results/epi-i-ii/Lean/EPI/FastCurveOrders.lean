import EPI.FastCurvePeelStep

/-! Peeling a family one layer at a time gives the required order on each branch. Representatives may vary from point to point. -/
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
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable (arc : Arc π) (zero : Related π 0 arc.step)
  (u₀ : Related π p₀.1 p₁.1) (u₁ : Related π p₀.2 p₁.2)
  (t : Coeff π j j') (e₀ : ExactOrder p₀ j 2) (e₁ : j' ∈ markedIdeal p₁ ^ 2)

include zero u₀ u₁ t e₀ e₁ in
theorem all_orders (a : ∀ i, Coeff π (W i) (W' i)) (r : Coeff π b₁ b')
    (l : assemble j' arc.step W' + j' ^ (m+1) * b' ∈ markedIdeal p₁ ^ n)
    (i : Fin (m+1)) :
    ∃ c, W i + j*c ∈ markedIdeal p₀ ^ (n-2*i.rev.val) := by
  induction m generalizing b₁ b' with
  | zero =>
    rw [show i = 0 by omega]
    exact ⟨_,at_head arc zero u₀ u₁ t e₀ a r l⟩
  | succ m ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Fin.rev_zero,Fin.val_last]
      exact ⟨_,at_head arc zero u₀ u₁ t e₀ a r l⟩
    obtain ⟨c,d,y,z⟩ := next_order arc zero u₀ u₁ t e₀ e₁ a r l
    have h : k.succ.rev.val = k.rev.val := by
      have a₁ := BiranII.rev_total k
      have a₂ := BiranII.rev_total k.succ
      rw [Fin.val_succ] at a₂
      omega
    rw [h]
    exact ih (W:=rest W) (W':=rest W') (fun i => a i.succ) y z k

include zero u₀ u₁ t e₀ e₁ in
theorem local_orders (a : ∀ i, Coeff π (W i) (W' i))
    (l : assemble j' arc.step W' ∈ markedIdeal p₁ ^ n) (i : Fin (m+1)) :
    ∃ c, W i + j*c ∈ markedIdeal p₀ ^ (n-2*i.rev.val) :=
  all_orders arc zero u₀ u₁ t e₀ e₁ a (polynomialLink π).zero (by rwa [mul_zero,add_zero]) i

end
end EPI.Incidence.Coble.FastCurve
