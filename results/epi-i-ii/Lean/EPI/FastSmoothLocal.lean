import EPI.FastSmoothRadial
import EPI.FastSmoothDirection

/-! Nonsingularity over all integral points reducing to an exceptional line controls every geometric direction and excludes extra plane singularities specializing to this center. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}

theorem ascends (l : q ∈ markedIdeal p ^ m) (r : w₀ 0 ≠ 0)
    (d : Singular (source p i₀ w₀) q) : Singular w₀ (strict p i₀ m q) := by
  have t : eval w₀ (strict p i₀ m q) = 0 :=
    (mul_eq_zero.mp ((strict_value i₀ w₀ l).symm.trans d.1)).resolve_left (pow_ne_zero _ r)
  refine ⟨t,fun j => ?_⟩
  rw [← diff_at_basis]
  have h := strict_diff i₀ w₀ (Pi.single j 1) l t
  rw [diff_zero d.2,LinearMap.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ r)

def Near (π : Place A K L) (p : L × L) (m : ℕ) (q : R L) :=
  ∀ i (v : Fin 2 → K) w, v 0 = 0 → At π v w → ¬ Singular w (strict p i m q)

theorem Near.exceptional (h : Near π p' m q') (l : Normalizes π)
    (o : q' ∈ markedIdeal p' ^ m) (i : Fin 2) (b : Z 0 = 0) :
    ¬ Singular Z (strict p' i m q') := by
  intro k
  obtain ⟨j,t,B,r,a,_,d⟩ := normalize_direction l (ray_ne i (Z 1))
  have w := ((singular_direction o i b).mp k).scale r
  rw [d] at w
  have v : At π ![0,t] ![0,B] := by
    intro n
    fin_cases n
    · exact Related.zero _
    exact a
  exact h j _ _ rfl v ((singular_direction o j rfl).mpr w)

theorem Near.only (h : Near π p' m q') (l : Normalizes π)
    (o : q' ∈ markedIdeal p' ^ m) (b : At π z Z) (c : At π z (markCoordinate p'))
    (s : Singular Z q') : Z = markCoordinate p' := by
  by_contra d
  obtain ⟨i,v,w,r,j,k,t⟩ := affine_lift l b c d
  exact h _ _ _ r j (ascends o k (t.symm ▸ s))

end
end EPI.Incidence.Coble.FastSmooth
