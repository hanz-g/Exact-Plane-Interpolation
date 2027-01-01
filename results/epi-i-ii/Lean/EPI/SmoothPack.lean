import EPI.SmoothData

/-! All changes of rings preserve the finite coordinate system. Recovering a bounded representative is exact over fields and over dual numbers alike. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


theorem decode_map (ρ : A →+* B) (a : Input → A) :
    (decode a).map ρ = decode (ρ ∘ a) := by
  apply Data.ext
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Data.map,decode]
    simp [Data.map,decode]
  · exact Seam.unpack_map _ _
  · rfl
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Data.map,decode]
    simp [Data.map,decode,Seam.unpack_map,Function.comp_def]
  funext i
  exact Seam.unpack_map _ _

theorem line_const (c : A) : ((X (0:Fin 2) + C c) : Bin A).coeff 0 = c := by
  simp [coeff_X]

theorem aux_short (h : Bounded b) (i : Levels) : b.aux i = 0 ∨
    (b.aux i).totalDegree < trims i := by
  rcases h.aux i with l|l
  · exact .inl l
  right
  unfold trims Seam.sizes
  omega

theorem Bounded.recover (h : Bounded b) : decode (encode b) = b := by
  apply Data.ext
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h.origin.symm
    simp only [decode,Fin.cases_succ,encode]
    rfl
  · exact unpack_pack (n:=7) (.inr (Nat.lt_succ_of_le h.degree))
  · rfl
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · obtain ⟨c,l⟩ := h.line
      simp [decode,encode,l]
    simp only [decode,Fin.cases_succ,encode]
    exact unpack_pack (n:=sizesW i) (.inr (Nat.lt_succ_of_le (h.layers i.succ)))
  funext i
  exact unpack_pack (aux_short h i)

theorem unpack_le (a : Column (n+1) → A) : (Seam.unpack a).totalDegree ≤ n := by
  rcases unpack_bound a with t|t
  · rw [t,totalDegree_zero];exact Nat.zero_le _
  omega

theorem decode_bound (a : Input → K) : Bounded (decode a) := by
  refine ⟨rfl,unpack_le _,⟨_,rfl⟩,fun i => ?_,short_inflate (fun j => a (.auxiliary j))⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · change (X (0:Fin 2) + C (a .constant)).totalDegree ≤ 1
    exact (totalDegree_add _ _).trans (by simp)
  simp only [decode,Fin.cases_succ]
  exact unpack_le _

end
end EPI.Incidence.Coble.Smoothing
