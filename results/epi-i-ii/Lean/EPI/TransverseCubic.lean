import EPI.TransverseFast

/-! Choose the old cubic through the nine unchanged sites. Its square is a unit at the original and the displaced first mark. -/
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
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}
variable {v₁ : Ten → K × K} {v' v₁' : Ten → L × L}
variable {q' j' : R L} {α : K} {dx' : Motion K}

def away (v : Ten → K × K) (f : R K) := eval (markCoordinate (v 0)) f ≠ 0

theorem away_square (t : Actual v nine f) : away v (f*f) :=
  fun e => (square_away t).2 (mem_one.mpr e)

theorem choice [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (p : MarkedPair π (site (point e)) v') (b : MarkedPair π (site (point e)) v₁') :
    Full v₁' nine ∧ ∃ q', Actual v₁' nine q' ∧ away v' (q'*q') := by
  refine ⟨full_primitive ((sample_bound e).transfer b.dim) (b.inj (sites_injective e))
    nine_primitive (nine_primitive.first e b.dim),?_⟩
  obtain ⟨q,f,d,_,t,_,k⟩ := b.equations nine_primitive
  refine ⟨f,t,?_⟩
  have r : ∀ i, Related π (markCoordinate (site (point e) 0) i)
      (markCoordinate (v' 0) i) := by
    intro i
    fin_cases i
    · exact (p 0).1
    exact (p 0).2
  have u := k.eval_pair r
  have l := away_square d
  unfold away at l ⊢
  rw [map_mul] at l ⊢
  exact (u.mul u).ne l

def SameNine (v v₁ : Ten → K × K) := ∀ i, i ≠ 0 → v₁ i = v i

def KeepNine (dx dx' : Motion K) := ∀ i, i ≠ 0 → dx' i = dx i

theorem sub_square (a : j ∈ sections v J) (b : j ≠ 0) (t : away v (q*q)) (c : K) :
    j + c • (q*q) ≠ 0 := by
  intro h
  have k := congrArg (eval (markCoordinate (v 0))) h
  rw [map_add,smul_eq_C_mul,map_mul,eval_C,map_zero,
    mem_one.mp (sextic_inside a).2,zero_add] at k
  have d := (mul_eq_zero.mp k).resolve_right t
  rw [d,zero_smul,add_zero] at h
  exact b h

end
end EPI.Incidence.Coble.Transverse
