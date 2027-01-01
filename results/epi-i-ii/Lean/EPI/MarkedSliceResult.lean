import EPI.MarkedSliceIdeals

/-! A common prime pair and determinantal coordinates for each choice of the four fixed marks. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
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
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}
variable {b b' : Ten → A × A} {S : Columns K} {u₀ u₁ : Axes A}

structure RegularPair (π : Place T K L) (x : Point K) (v : Ten → L × L)
    (f p : R L) : Prop extends PrimePair π x v f p where
  charts : ∀ τ : Fin 4 ↪ Ten, ∃ H k S, H.four = τ ∧ Adapted v f p H k S

theorem regular_pair (t : PrimePair π x v' f' p') : RegularPair π x v' f' p' := by
  refine ⟨t,fun τ => ?_⟩
  obtain ⟨H,k,b⟩ := t.disk τ
  obtain ⟨S,u⟩ := adapted b
  exact ⟨H,k,S,b.frame,u⟩

theorem geometric_regular [IsAlgClosed K] [CharZero K] (e : FieldOfDefinition →+* K) :
    ∃ v f p, RegularPair (standard K) (point e) v f p := by
  obtain ⟨v,f,p,t⟩ := geometric_prime_pair e
  exact ⟨v,f,p,regular_pair t⟩

theorem complex_regular :
    ∃ v f p, RegularPair (standard ℂ) (Marked.marked ℂ) v f p := geometric_regular _

end
end EPI.Incidence.Coble.MarkedSlice
