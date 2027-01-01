import EPI.FastSmoothFirstSimple

/-! The two distinguished endpoints use the same determinant identity. They avoid the old line, so no tangency alternative remains in its chart. -/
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
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {f₀ : R K} {s t₀ : Rat K} {W₀ : Levels → R K}

theorem first_fiber [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Seed (point e) w₁ r₀) (a : Aligned (point e) f₀)
    (l : Nodal (point e) j) (m : Jets j f₀ w₁ g₁) (h : w₀ 0 = 0)
    (q : eval w₀ (strict (0,0) i 2 j) = 0) :
    SimpleFinite (fiberAt w₀ (firstLayer i (fixedRows j f₀ w₁ g₁))) := by
  have o (i : Levels) : fixedRows j f₀ w₁ g₁ i ∈ markedIdeal (0,0) ^ (1+2*i.val) :=
    (m i).remainder
  have p := row_profile l u f₀ g₁
  rw [first_cone l h] at q
  rcases at_origin_directions l (ray_ne _ _) q with ⟨t,y,d⟩|⟨t,y,d⟩
  · refine first_simple e u a p o (z:=![0,1]) (by simp [axis]) h (t:=t) ?_
      (by rw [v_start];exact (opens e).base)
      (by rw [(endpoints_finite _).1];exact pairs_ne e) y
    simpa [Image.U,Image.W,map_ofNat] using d
  refine first_simple e u a p o (z:=![1,0]) (by simp [axis]) h (t:=t) ?_
    (by rw [v_end];exact one_ne_zero) (by rw [(endpoints_finite _).2];exact one_ne_zero) y
  simpa [Image.U,Image.W,map_ofNat] using d

theorem first_regular [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (u : Seed (point e) w₁ r₀) (a : Aligned (point e) f₀) (l : Equation (point e) F)
    (m : Jets (affine F) f₀ w₁ g₁) :
    FirstTest (affine F) (fixedRows (affine F) f₀ w₁ g₁) := by
  have o := Seam.node e l
  have n := nondeg_of_split (split_polar e l 0)
  rw [first_site] at n
  intro i z h
  refine ⟨?_,PlaneBlowup.node o.order.1 n i h,?_,first_fiber e u a o m h⟩
  · rw [first_lead m u.base]
    exact simple_line _ _
  rw [first_lead m u.base,first_cone o h,(ray_diff i 0 z 0).1]
  exact fun q y => (origin_avoids_line o (ray_ne _ _) q y).elim

end
end EPI.Incidence.Coble.FastSmooth
