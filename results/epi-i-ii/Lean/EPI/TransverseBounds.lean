import EPI.TransverseReturn

/-! Uniform degree bounds survive nilpotents. In particular the assembled infinitesimal section still lies in the original degree-67 ambient space. -/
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

theorem raw_bound [Nontrivial A] (a : Input → A) : Bounded (decode a) := by
  refine ⟨rfl,unpack_le _,⟨_,rfl⟩,fun i => ?_,fun i => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · change (X (0:Fin 2) + C (a .constant)).totalDegree ≤ 1
      exact (totalDegree_add _ _).trans (by simp)
    simp only [decode,Fin.cases_succ]
    exact unpack_le _
  have t := unpack_bound (n:=trims i) (fun j => a (.auxiliary ⟨i,j⟩))
  refine t.imp_right ?_
  change ((decode a).aux i).totalDegree < trims i → ((decode a).aux i).totalDegree + 2 < 1 + 2 * i.val
  unfold trims Seam.sizes
  omega

theorem aux_initial (t : Bounded b) : b.aux 0 = 0 := (t.aux 0).resolve_right (by simp)

theorem section_degree (t : Bounded b) (h : A) : (sectionAt b h).totalDegree ≤ 67 := by
  rw [sectionAt,combineAt,eval_poly]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_mul _ _) (totalDegree_pow _ _)).trans
  rw [totalDegree_C,mul_zero,add_zero]
  have q := (totalDegree_pow b.sextic i.rev.val).trans (Nat.mul_le_mul_left _ t.degree)
  have := t.layers i
  have := BiranII.rev_total i
  omega

theorem section_map (ρ : A →+* B) (b : Data A) (h : A) :
    MvPolynomial.map ρ (sectionAt b h) = sectionAt (b.map ρ) (ρ h) :=
  combineAt_map _ _ _ _

end
end EPI.Incidence.Coble.Transverse
