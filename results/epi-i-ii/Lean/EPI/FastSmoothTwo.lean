import EPI.FastSmoothLeading

/-! A nonzero binary quadratic cannot admit a third projective zero. The statement uses actual direction vectors and keeps the rescaling nonzero. -/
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

theorem two_directions (l : q.IsHomogeneous 2) (r : q ≠ 0)
    (a : eval w₀ q = 0) (b : eval v₀ q = 0) (c : wedge w₀ v₀ ≠ 0)
    (n : z ≠ 0) (h : eval z q = 0) :
    (∃ s : K, s ≠ 0 ∧ w₀ = s • z) ∨ (∃ s : K, s ≠ 0 ∧ v₀ = s • z) := by
  have f : w₀ ≠ 0 := fun t => c (by simp [wedge,t])
  have g : v₀ ≠ 0 := fun t => c (by simp [wedge,t])
  obtain ⟨p,k,e⟩ := Torsion.point_factor (d:=1) (Function.ne_iff.mp g) l b
  rw [← e,map_mul,vanishing] at a
  obtain ⟨w,u,y⟩ := Torsion.point_factor (d:=0) (Function.ne_iff.mp f) k
    ((mul_eq_zero.mp a).resolve_left c)
  have t : eval z w ≠ 0 :=
    fun a => r (by rw [← e,← y,Image.constant_zero u a,mul_zero,mul_zero])
  rw [← e,← y,map_mul,map_mul,vanishing,vanishing] at h
  rcases mul_eq_zero.mp h with h|h
  · obtain ⟨s,d⟩ := (parallel_pair.mpr h).symm.scale n
    exact .inr ⟨s,fun a => g (by rw [d,a,zero_smul]),d⟩
  obtain ⟨s,d⟩ := (parallel_pair.mpr ((mul_eq_zero.mp h).resolve_right t)).symm.scale n
  exact .inl ⟨s,fun a => f (by rw [d,a,zero_smul]),d⟩

theorem at_origin_directions (l : Nodal x₀ j) (k : z ≠ 0) (v : eval z (top 2 j) = 0) :
    (∃ s : K, s ≠ 0 ∧ ![16,1] = s • z) ∨ (∃ s : K, s ≠ 0 ∧ ![x₀ 4,0] = s • z) := by
  have p := endpoints_zero l.chart l.order.1 (by rw [l.vanishes]; exact Along.zero _)
  have h := l.order.initial
  rw [unshift] at h
  have c : wedge ![16,1] ![x₀ 4,0] ≠ 0 := by
    simpa [wedge] using (show x₀ 4 ≠ 0 from l.chart.top)
  exact two_directions (homogeneousComponent_isHomogeneous _ _) h p.1 p.2 c k v

theorem origin_avoids_line [CharZero K] (l : Nodal x₀ j)
    (k : z ≠ 0) (v : eval z (top 2 j) = 0) : z 0 ≠ 0 := by
  intro h
  rcases at_origin_directions l k v with ⟨_,_,d⟩|⟨_,_,d⟩
  · have u := congrFun d 0
    simp [h] at u
  have u := congrFun d 0
  simp [h] at u
  exact l.chart.top u

end
end EPI.Incidence.Coble.FastSmooth
