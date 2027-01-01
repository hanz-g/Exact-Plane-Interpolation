import EPI.MarkedGermNormalize

/-! Full row rank of the 2393 original marked equations with a projective frame and both projective scalings fixed. -/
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


def motionSites (dx : Motion K) (i : Ten) : K × K := (dx i 0,dx i 1)

theorem motion_coordinates (dx : Motion K) (f p : R K) :
    motion (coordinates (motionSites dx) f p) = dx := by
  funext i k
  fin_cases k <;> rfl

def Good (H : Chart) (f p : R K) := pack 68 f H.f ≠ 0 ∧ pack 7 p H.slow ≠ 0

theorem normalized (t : MarkedResult π (point e) v' f' p') (τ : Fin 4 ↪ Ten) :
    ∃ H : Chart, H.four = τ ∧ Good H f' p' := by
  obtain ⟨i,k⟩ := pivot (n:=68) t.fast_ne (Nat.lt_succ_of_le (mem_sections.mp t.fast_mem).1)
  obtain ⟨j,l⟩ := pivot (n:=7) t.slow_actual.nz (Nat.lt_succ_of_le (mem_sections.mp t.slow_actual.mem).1)
  exact ⟨⟨τ,i,j⟩,rfl,k,l⟩

theorem rank (t : MarkedResult π (point e) v' f' p') (h : Good H f' p') :
    Function.Surjective (derivative H (coordinates v' f' p')) := by
  intro y
  let u : Four L := fun i k => y (.inr (.inr (.inl (i,k))))
  let F : Values L fast := fun i => y (.inl i)
  let S : Values L slow := fun i => y (.inr (.inl i))
  obtain ⟨dx,d,k⟩ := choose_motion t H.four u
    ((LinearMap.range (Normal.matrix v' fast).mulVecLin).mkQ F,
     (LinearMap.range (Normal.matrix v' slow).mulVecLin).mkQ S)
  obtain ⟨r,dr,j,n⟩ := restore t.fast_mem h.1 (dx:=dx) (Y:=F) (congrArg Prod.fst d)
    (y (.inr (.inr (.inr 0))))
  obtain ⟨s,ds,l,m⟩ := restore t.slow_actual.mem h.2 (dx:=dx) (Y:=S) (congrArg Prod.snd d)
    (y (.inr (.inr (.inr 1))))
  refine ⟨coordinates (motionSites dx) r s,funext fun i => ?_⟩
  rcases i with i|i|i
  · rw [fast_test,marks_coordinates,fast_coordinates _ _ (mem_sections.mp t.fast_mem).1,
      fast_coordinates _ _ dr,motion_coordinates,j]
  · rw [slow_test,marks_coordinates,slow_coordinates _ _ (mem_sections.mp t.slow_actual.mem).1,
      slow_coordinates _ _ ds,motion_coordinates,l]
  rw [fixed_test]
  rcases i with ⟨i,z⟩|i
  · have a := congrFun (congrFun k i) z
    fin_cases z <;> exact a
  fin_cases i
  · exact n
  exact m

end
end EPI.Incidence.Coble.Germ
