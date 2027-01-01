import EPI.FastCurveCount

/-! A layer with zero trace splits as a sextic multiple and a parameter multiple. Both quotients retain the required degree bounds. -/
namespace EPI.Incidence.Coble.FastCurve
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
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}

theorem divisible [CharZero K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (v : atNode (point e) f = 0) : affine F ∣ f := by
  obtain ⟨G,h,rfl⟩ := lift_form (le_refl f.totalDegree)
  have z := affine_formula (point e) h
  rw [v,mul_zero] at z
  exact map_dvd affine ((l.criterion (opens e) (point_solves e) _).mp
    (inc_inj (z.symm.trans (map_zero _).symm)))

theorem divide_both (arc : Arc π) (h : Coeff π j j') (t : j.totalDegree = 6)
    (v : j'.totalDegree ≤ 6) (nz : j ≠ 0) (l : Coeff π f f') (u : j ∣ f)
    (y : f'.totalDegree ≤ d+6) :
    ∃ (p : R K) (p' : R L) (q : R K) (q' : R L), Coeff π p p' ∧ Coeff π q q' ∧ p'.totalDegree ≤ d ∧
      q'.totalDegree ≤ d+6 ∧ f' = j' * p' + C arc.step * q' := by
  obtain ⟨p,rfl⟩ := u
  have b : p.totalDegree ≤ d := by
    by_cases z : p = 0
    · simp [z]
    have a := (degree_le l).trans y
    rw [totalDegree_mul_of_isDomain nz z,t] at a
    omega
  obtain ⟨p',a,c⟩ := lift_supported π p
  have d₀ : p'.totalDegree ≤ d :=
    Finset.sup_le (fun _ i => (le_totalDegree (c i)).trans b)
  have r := (polynomialLink π).sub l ((polynomialLink π).mul h a)
  rw [sub_self] at r
  obtain ⟨q,q',s,g⟩ := step_div arc r
  have z : q'.totalDegree ≤ d+6 := by
    by_cases b : q' = 0
    · simp [b]
    have p := (totalDegree_sub f' (j'*p')).trans (max_le y
      ((totalDegree_mul _ _).trans (by omega)))
    rw [g,totalDegree_mul_of_isDomain (C_ne_zero.mpr arc.nonzero) b] at p
    omega
  exact ⟨p,p',q,q',a,s,d₀,z,by rw [← g,add_sub_cancel]⟩

end
end EPI.Incidence.Coble.FastCurve
