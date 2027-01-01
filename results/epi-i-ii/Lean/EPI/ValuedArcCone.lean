import EPI.ValuedArcProjective

/-! The radial derivative of the initial form computes the first nonzero test along a moving direction. Alignment excludes both tangent directions of the first node. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}

theorem top_deriv (q : R K) (i : Fin 2) (d : ℕ) :
    top d (pderiv i q) = pderiv i (top (d+1) q) := by
  ext m
  rw [top,top,coeff_homogeneousComponent,coeff_pderiv,coeff_pderiv,coeff_homogeneousComponent,
    map_add Finsupp.degree,Finsupp.degree_single]
  split <;> simp_all

theorem radial_value (q : R K) (d : ℕ) (z : Fin 2 → K) :
    eval z (top d (direction z q)) = ((d+1:ℕ):K) * eval z (top (d+1) q) := by
  have t : top d (direction z q) = direction z (top (d+1) q) := by
    rw [direction,direction,top,map_sum]
    simp only [homogeneousComponent_C_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (C (z i)*·) (top_deriv q i d)
  rw [t,direction_at]
  exact diff_euler (homogeneousComponent_isHomogeneous _ _) _

theorem escapes {x : Point K} (t : Nodal x j) (l : Aligned x (direction z j))
    (nz : pairs x ≠ 0) : eval z (top 2 j) ≠ 0 := by
  intro r
  have m : eval z (top 1 (direction z j)) = 0 := by rw [radial_value,r,mul_zero]
  have u := endpoints_zero t.chart t.order.1 (by rw [t.vanishes];exact Along.zero _)
  have h := t.order.initial
  rw [unshift] at h
  obtain ⟨q,d,e⟩ := crossing_factor (n:=0) t.chart
    (homogeneousComponent_isHomogeneous 2 j) u.1 u.2
  have a : eval z q ≠ 0 := fun k => h (by rw [e,Image.constant_zero d k,mul_zero])
  have v : z ≠ 0 := by
    rintro rfl
    have b := l.finish
    simp [direction,atEnd] at b
  have b : ∀ w : Fin 2 → K, w ≠ 0 → eval z (vanishAt w) = 0 →
      eval w (top 1 (direction z j)) = 0 := by
    intro w n g
    rw [vanishing] at g
    obtain ⟨c,p⟩ := (parallel_pair.mpr g).scale n
    have k : c ≠ 0 := fun y => v (by rw [p,y,zero_smul])
    conv_lhs at m => lhs;rw [p]
    rw [(homogeneousComponent_isHomogeneous 1 (direction z j)).eval_smul,pow_one] at m
    exact (mul_eq_zero.mp m).resolve_left k
  rw [e,map_mul] at r
  have g := (mul_eq_zero.mp r).resolve_right a
  rw [crossing,map_mul] at g
  rcases mul_eq_zero.mp g with c|c
  · have y := l.start
    rw [atStart,b _ (fun h => one_ne_zero (congrFun h 1)) c,mul_zero] at y
    exact (neg_ne_zero.mpr (pow_ne_zero 2 nz)) y.symm
  have y := l.finish
  rw [atEnd,b _ (fun h => t.chart.top (congrFun h 0)) c] at y
  exact (neg_ne_zero.mpr one_ne_zero) y.symm

end
end EPI.Incidence.Coble.ValuedArc
