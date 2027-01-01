import EPI.TransverseFour

/-! After fixing a projective frame the mark velocities still reach all eleven obstructions. The frame itself accounts for eight independent motions. -/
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
variable {i j₀ k l₀ : Ten} {p₁ : K × K} {ℓ : R K}
variable {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}


theorem four_motions (o : general v) (b : f ∈ sections v fast) (h : p ∈ sections v slow)
    (τ : Fin 4 ↪ Ten) (u : Four K) :
    ∃ dx, jointMap v f p dx = 0 ∧ readFour K τ dx = u := by
  choose y t k using fun i => single_motion o b h τ i (u i)
  refine ⟨∑ i, y i,by simp [t],?_⟩
  rw [map_sum]
  funext i
  simp [k,Finset.sum_apply,Pi.single_apply]

abbrev Slice (K : Type*) [Field K] (τ : Fin 4 ↪ Ten) :=
  LinearMap.ker (readFour K τ)

def sliced (v : Ten → K × K) (f p : R K) (τ : Fin 4 ↪ Ten) :=
  (jointMap v f p).domRestrict (Slice K τ)

theorem MarkedResult.slice (a : MarkedResult π (point e) v' f' p')
    (τ : Fin 4 ↪ Ten) : Function.Surjective (sliced v' f' p' τ) := by
  intro y
  obtain ⟨w,rfl⟩ := a.onto y
  obtain ⟨z,t,k⟩ := four_motions (projective_frame a.rigid.1.marks)
    a.fast_mem a.slow_actual.mem τ (readFour L τ w)
  refine ⟨⟨w-z,LinearMap.mem_ker.mpr (by rw [map_sub,k,sub_self])⟩,?_⟩
  change jointMap v' f' p' (w-z) = _
  rw [map_sub,t,sub_zero]

theorem slice_dimension (K : Type*) [Field K] (τ : Fin 4 ↪ Ten) :
    finrank K (Slice K τ) = 12 := by
  have a : Function.Surjective (readFour K τ) := by
    intro u
    exact ⟨Function.extend τ u 0,funext fun i => τ.injective.extend_apply u 0 i⟩
  have h := (readFour K τ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr a,finrank_top] at h
  simp only [Four,Motion,Vec,Ten,finrank_pi_fintype,finrank_self,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  unfold Slice
  exact Nat.add_left_cancel (show 8 + finrank K (LinearMap.ker (readFour K τ)) = 8 + 12 from h)

end
end EPI.Incidence.Coble.Transverse
