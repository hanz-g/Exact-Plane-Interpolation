import EPI.ImplicitRelative

/-! The expanded system remains smooth at the geometric generic point, at fixed nonzero parameter. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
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
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}

theorem rank (a : Function.Injective σ) (t : Solution s y)
    (r : Function.Surjective (jacobian s)) :
    Function.Surjective (Implicit.linearPart equations (σ PowerSeries.X) (σ ∘ y)) := by
  have m : finrank K (LinearMap.range (jacobian s)) ≤
      finrank L (LinearMap.range (Implicit.linearPart equations (σ PowerSeries.X) (σ ∘ y))) := by
    apply Rigidity.rank_specializes (seriesPlace a) _ _ (Implicit.linearPart equations PowerSeries.X y)
    · intro z
      change PowerSeries.constantCoeff ∘ _ = _
      rw [Implicit.linearPart_map,PowerSeries.constantCoeff_X,t.center,Implicit.linearPart_zero]
      rfl
    intro z
    exact Implicit.linearPart_map σ equations PowerSeries.X y z
  rw [LinearMap.range_eq_top.mpr r,finrank_top,finrank_pi] at m
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rwa [finrank_pi]

def Onto (h : K) (X₀ : Input → K) :=
  ∀ Y : Output → K, ∃ z, (decode (vary X₀ z)).total (jet h 0) = eps ∘ Y

theorem generic_onto (a : Function.Injective σ) (t : Solution s y)
    (r : Function.Surjective (jacobian s)) : Onto (σ PowerSeries.X) (σ ∘ y) := by
  intro Y
  obtain ⟨z,k⟩ := rank a t r Y
  refine ⟨z,?_⟩
  rw [← Smoothing.evaluate,Implicit.evaluated,k,Smoothing.evaluate]
  have h := t.satisfies σ
  unfold generic at h
  rw [h]
  rfl

end
end EPI.Incidence.Coble.Transverse
