import EPI.FastSmoothSpecialize

/-! The two sheets of an ordinary node meet the exceptional divisor transversely. At the other nine marks this settles the leading coefficient of the fast stack. -/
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
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}

theorem angular (l : j ∈ markedIdeal p ^ 2) (d : Nondeg (markCoordinate p) j)
    (v : z 0 = 0) (h : eval z (strict p i 2 j) = 0) :
    eval z (pderiv 1 (strict p i 2 j)) ≠ 0 := by
  intro r
  have c := cone_critical (homogeneousComponent_isHomogeneous _ _)
    ((exceptional_value i l v).symm.trans h) ((exceptional_partial i l v).symm.trans r)
  refine ray_ne i (z 1) (d _ fun k => ?_)
  exact (quadratic_gradient p _ k j).symm.trans (c k)

theorem source_center (p : K × K) (i : Fin 2) (v : z 0 = 0) :
    source p i z = markCoordinate p := funext fun j => by rw [source,v,zero_mul,zero_add]

theorem old_gradient (l : w₁ 0 = X 0) (p : K × K) (i : Fin 2) (v : z 0 = 0) :
    eval z (pderiv 0 (oldLayer p i w₁ 0)) = markCoordinate p 0 ∧
      eval z (pderiv 1 (oldLayer p i w₁ 0)) = 0 := by
  rw [oldLayer,ite_eq_left rfl,l]
  simp [v,polar_value,source_center p i v]

theorem old_cross (l : w₁ 0 = X 0) (a : markCoordinate p 0 ≠ 0)
    (u : j ∈ markedIdeal p ^ 2) (d : Nondeg (markCoordinate p) j)
    (v : z 0 = 0) (h : eval z (strict p i 2 j) = 0) :
    ¬ Tangent z (strict p i 2 j) (oldLayer p i w₁ 0) := by
  intro b
  have t := b 0 1
  obtain ⟨r,s⟩ := old_gradient l p i v
  rw [r,s,zero_mul] at t
  exact mul_ne_zero a (angular u d v h) t

end
end EPI.Incidence.Coble.FastSmooth
