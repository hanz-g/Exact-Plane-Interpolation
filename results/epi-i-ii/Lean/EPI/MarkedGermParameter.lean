import EPI.MarkedGermDirection

/-! A single coordinate of an unfixed mark completes the incidence equations to a square system with invertible linearization. -/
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

def extended (H : Chart) (k : Ten × Fin 2) : Option Conditions → Implicit.Expression Variables :=
  fun i => i.elim (MvPolynomial.X (some (.inl k))) (equations H)

theorem extended_read (H : Chart) (k : Ten × Fin 2) (x : Variables → A) (h : A) :
    Implicit.run (extended H k) h x = fun i => i.elim (x (.inl k)) (read H x) := by
  funext i
  cases i with
  | none => exact Implicit.input h x (.inl k)
  | some i => exact congrFun (evaluate H x h) i

theorem extended_derivative (H : Chart) (k : Ten × Fin 2) (x z : Variables → K) :
    Implicit.differential (extended H k) x z =
      fun i => i.elim (z (.inl k)) (derivative H x z) := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    have d := congrFun (Implicit.formula (extended H k) x z) none
    rw [extended_read] at d
    exact (congrArg TrivSqZeroExt.snd d).symm

theorem square (t : Function.Surjective (derivative H Z))
    (a : derivative H Z V = 0) (d : V (.inl k) ≠ 0) :
    Function.Bijective (Implicit.differential (extended H k) Z) := by
  have p : Function.Surjective (Implicit.differential (extended H k) Z) := by
    intro y
    obtain ⟨z,h⟩ := t (y ∘ some)
    let c := (y none-z (.inl k)) / V (.inl k)
    refine ⟨z+c • V,?_⟩
    rw [extended_derivative,map_add,h,map_smul,a,smul_zero,add_zero]
    funext i
    cases i with
    | none =>
      change z (.inl k) + c * V (.inl k) = _
      unfold c
      rw [div_mul_cancel₀ _ d,add_sub_cancel]
    | some i => rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_pi,finrank_pi,Fintype.card_option,counts.1,counts.2])).mpr p,p⟩

def Regular (H : Chart) (Z : Variables → K) (k : Ten × Fin 2) :=
  (∀ i, H.four i ≠ k.1) ∧ Function.Bijective (Implicit.differential (extended H k) Z)

theorem parameter (t : MarkedResult π (point e) v' f' p') (h : Good H f' p') :
    ∃ k, Regular H (coordinates v' f' p') k := by
  obtain ⟨z,k,a,b⟩ := direction t h
  refine ⟨k,fun i d => b ?_,square (rank t h) a b⟩
  have x := fixed_test H (coordinates v' f' p') z (.inl (i,k.2))
  rw [a,Pi.zero_apply] at x
  change 0 = z (.inl (H.four i,k.2)) at x
  rwa [d,Prod.mk.eta,eq_comm] at x

end
end EPI.Incidence.Coble.Germ
