import EPI.SeamFreeRows

/-! Kernel of the fixed-configuration part of the differential. After eliminating the auxiliary jets, the only freedom is addition of multiples of the marked sextic. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

theorem zero_plane (x : Point K) (n : ℕ) : Planar x n 0 0 :=
  ⟨Submodule.zero_mem _,0,isHomogeneous_zero ..,map_zero _,by simp⟩

theorem zero_trace [CharZero K] (e : FieldOfDefinition →+* K) (u : Aligned (point e) f)
    (l : ∀ i, (r i).IsHomogeneous 22)
    (t : ∀ i, Planar (point e) i.val (w i) (r i))
    (c : Orders (point e) f w) (b : r 0 = 0) : r = 0 := by
  have h := (frame_criterion (polynomial_bidegree (m:=11) l)).mp (c.recover e t u)
  have z : generated (axis K) (conic K) 11 0 := ⟨0,isHomogeneous_zero ..,by rw [map_zero,map_zero]⟩
  have d := Bridge.unique h z (by rw [leading,b,map_zero])
  funext i
  rw [← coeff_poly r i,d]
  rfl

theorem fixed_orders (a : Nodal x j) (h : Small (fixedRows j f w g₀)) :
    Orders x f w := fun i => a.restrict (g:=g₀ i) (h i)

theorem Free.kernel [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Free (point e) w) (a : Equation (point e) F)
    (u : Aligned (point e) f) (h : Small (fixedRows (affine F) f w g₀)) :
    w 0 = 0 ∧ ∀ i : Fin 11, ∃ g ∈ sections (site (point e)) (layer i.val 0),
      w i.succ = affine F * g := by
  have k := node e a
  have b := fixed_simple u.order k.order.1 (g₀:=g₀) (w:=w)
    (fun i => Ideal.pow_le_pow_right (by omega) (h i))
  obtain ⟨r,v,d,s⟩ := l.traces b
  have t := zero_trace e u d s (fixed_orders k h) v
  subst r
  refine ⟨l.simple_zero (b 0),fun i => ?_⟩
  have j := plane_difference (s i.succ) (zero_plane _ _) a
  rw [sub_zero] at j
  obtain ⟨g,y⟩ := j
  refine ⟨g,?_,y⟩
  have m := l.layer_mem i.succ
  rw [y] at m
  have z := (affine_sextic e a).1.divide (layer_nonneg _ _) m
  rwa [Fin.val_succ,peel_sections _ _ (by decide : 0 ≤ 2)] at z

end
end EPI.Incidence.Coble.Seam
