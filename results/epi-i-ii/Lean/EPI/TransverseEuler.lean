import EPI.TransverseBoth

/-! Projective vector fields preserving every marked jet condition. Use one linear form times one fixed homogeneous direction; Euler's relation lowers the degree of the affine expression. -/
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

theorem preserves (I : Ideal (R K)) (m : ℕ) (u : f ∈ I^m) (v : p ∈ I)
    (i : Fin 2) : p * pderiv i f ∈ I^m := by
  induction m generalizing f with
  | zero => simp
  | succ m t =>
    rw [pow_succ] at u ⊢
    refine Submodule.smul_induction_on u ?_ ?_
    · intro r hr s hs
      rw [smul_eq_mul,pderiv_mul,mul_add,mul_left_comm p r,← mul_assoc p _ s]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (t hr) hs)
        (Ideal.mul_mem_mul hr (Ideal.mul_mem_right _ _ v))
    intro a b l r
    rw [map_add,mul_add]
    exact Ideal.add_mem _ l r

def radial (p : K × K) (f : R K) (d : ℕ) :=
  d • f + ∑ i, (C (markCoordinate p i) - X i) * pderiv i f

theorem polar_identity (p : K × K) (t : F.IsHomogeneous d) :
    radial p (affine F) d = affine (direction (planePoint p) F) := by
  rw [radial,← map_nsmul,← t.sum_X_mul_pderiv,direction]
  simp only [Normal.dehom_derivative,Fin.sum_univ_two,Fin.sum_univ_three]
  rw [show markCoordinate p 1 = p.2 from rfl]
  simp [planePoint,affine,markCoordinate]
  ring

theorem radial_degree (p : K × K) (t : f.totalDegree ≤ d) :
    (radial p f d).totalDegree ≤ d-1 := by
  obtain ⟨F,a,rfl⟩ := lift_form t
  rw [polar_identity p a]
  apply affine_degree
  exact IsHomogeneous.sum _ _ _ fun _ _ => a.pderiv.C_mul _

end
end EPI.Incidence.Coble.Transverse
