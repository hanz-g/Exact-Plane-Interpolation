import EPI.MarkedGermParameter

/-! A formal disk on the four-mark slice. At every nilpotent order the value of the chosen coordinate is free and determines the full normalized incidence uniquely. -/
namespace EPI.Incidence.Coble.Germ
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
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}
variable {Z V : Variables → K} {H : Chart}

open Deform

variable {g₀ : R K} {i : Column n} {Y : Values K a}

variable {ρ : A →+* K} {al : K →+* A} {I : Ideal A}
variable {W W' : Variables → A} {k : Ten × Fin 2}

theorem both_iff (H : Chart) (al : K →+* A) (Z : Variables → K) (W : Variables → A) :
    OnLocus H .both al Z W ↔ read H W = al ∘ read H Z := by
  refine ⟨fun t => funext fun i => t i ?_,fun t i _ => congrFun t i⟩
  rcases i with i|i|i <;> simp [selected]

def output (H : Chart) (al : K →+* A) (Z : Variables → K) (u : A) (i : Option Conditions) :=
  i.elim u (al ∘ read H Z)

theorem output_base (p : ∀ y, ρ (al y) = y) {u : A}
    (t : ρ u = Z (.inl k)) (H : Chart) :
    ρ ∘ output H al Z u = Implicit.run (extended H k) 0 Z := by
  rw [extended_read]
  funext i
  cases i
  · exact t
  exact p _

theorem output_iff (H : Chart) (k : Ten × Fin 2) (al : K →+* A)
    (Z : Variables → K) (u h : A) (W : Variables → A) :
    Implicit.run (extended H k) h W = output H al Z u ↔
      W (.inl k) = u ∧ OnLocus H .both al Z W := by
  rw [extended_read,both_iff]
  refine ⟨fun t => ⟨congrFun t none,funext fun i => congrFun t (some i)⟩,?_⟩
  rintro ⟨h,l⟩
  rw [h,l]
  rfl

theorem Regular.disk (h : Regular H Z k) (p : ∀ y, ρ (al y) = y)
    (r : IsNilpotent (RingHom.ker ρ)) (u : A) (t : ρ u = Z (.inl k)) :
    ∃! W, ρ ∘ W = Z ∧ W (.inl k) = u ∧ OnLocus H .both al Z W := by
  simp_rw [← output_iff H k al Z u (0:A)]
  exact Implicit.artin_inverse p r h.2 (output_base p t H)

theorem Regular.series (h : Regular H Z k) (u : PowerSeries K)
    (t : PowerSeries.constantCoeff u = Z (.inl k)) :
    ∃ W, PowerSeries.constantCoeff ∘ W = Z ∧ W (.inl k) = u ∧
      OnLocus H .both PowerSeries.C Z W := by
  obtain ⟨W,v,b⟩ := Implicit.prescribe _ _ h.2.2
    (output_base (al:=PowerSeries.C) PowerSeries.constantCoeff_C t H)
  exact ⟨W,b,(output_iff _ _ _ _ _ _ _).mp v⟩

end
end EPI.Incidence.Coble.Germ
