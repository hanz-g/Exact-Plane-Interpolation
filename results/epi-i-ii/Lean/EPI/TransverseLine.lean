import EPI.TransverseProjective

/-! A projective motion vanishing at three marks and moving the fourth towards any chosen one of them. -/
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

def through (y z : K × K) : R K :=
  C (z.1-y.1)*(X 1-C y.2) - C (z.2-y.2)*(X 0-C y.1)

theorem through_eval (v : Ten → K × K) (k l i : Ten) :
    eval (markCoordinate (v i)) (through (v k) (v l)) = area v k l i := by
  simp only [through,map_sub,map_mul,eval_X,eval_C]
  rfl

theorem through_bound (y z : K × K) : (through y z).totalDegree ≤ 1 := by
  have h (a b : K) (i : Fin 2) : (C a*(X i-C b)).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  exact (totalDegree_sub _ _).trans (max_le (h _ _ _) (h _ _ _))

def toward (v : Ten → K × K) (i j k l : Ten) :=
  (area v k l i)⁻¹ • field v (through (v k) (v l)) (v j)

theorem toward_invisible (b : f ∈ sections v a) (d : 0 < a.1.toNat)
    (i j k l : Ten) : differential v a f (toward v i j k l) = 0 := by
  rw [toward,map_smul,invisible b d (through_bound ..),smul_zero]

theorem toward_moves (n : area v k l₀ i ≠ 0) (j : Ten) :
    toward v i j k l₀ i = markCoordinate (v j) - markCoordinate (v i) := by
  funext z
  simp only [toward,Pi.smul_apply,smul_eq_mul,field,through_eval,Pi.sub_apply,inv_mul_cancel_left₀ n]

theorem toward_still (v : Ten → K × K) (i j k l : Ten) :
    toward v i j k l j = 0 ∧ toward v i j k l k = 0 ∧ toward v i j k l l = 0 := by
  have a : area v k l k = 0 := by simp [area]
  have b : area v k l l = 0 := by simp [area,mul_comm]
  refine ⟨funext fun z => ?_,funext fun z => ?_,funext fun z => ?_⟩ <;>
    simp [toward,field,through_eval,a,b]

theorem span_two (n : area v i j₀ k ≠ 0) (u : Vec K) :
    ∃ a b : K, a • (markCoordinate (v j₀) - markCoordinate (v i)) +
      b • (markCoordinate (v k) - markCoordinate (v i)) = u := by
  refine ⟨(u 0 * ((v k).2 - (v i).2) - u 1 * ((v k).1 - (v i).1)) / area v i j₀ k,
    (((v j₀).1 - (v i).1) * u 1 - ((v j₀).2 - (v i).2) * u 0) / area v i j₀ k,?_⟩
  have a (p : K × K) : markCoordinate p 0 = p.1 := rfl
  have b (p : K × K) : markCoordinate p 1 = p.2 := rfl
  funext m
  rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) m with rfl|rfl <;> simp only [Pi.add_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,a,b] <;> field_simp <;> unfold area <;> ring

end
end EPI.Incidence.Coble.Transverse
