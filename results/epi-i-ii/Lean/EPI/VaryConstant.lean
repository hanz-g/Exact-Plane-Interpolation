import EPI.VaryProfile

/-! A matched frame of binary forms remains a frame after extending constants. Vanishing orders of plane polynomials are preserved under the same operation. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}


theorem jet_map (φ : K →+* L) (l : f ∈ markedIdeal (0,0) ^ m) :
    MvPolynomial.map φ f ∈ markedIdeal (0,0) ^ m := by
  rw [marked_iff] at l ⊢
  intro i j t
  have z := l i j t
  rw [unshift] at z
  rw [unshift,coeff_map,z,map_zero]

theorem jet_back (t : Coeff π f f') (l : f' ∈ markedIdeal (0,0) ^ m) :
    f ∈ markedIdeal (0,0) ^ m := by
  rw [marked_iff] at l ⊢
  intro i j h
  have z := l i j h
  rw [unshift] at z ⊢
  exact (t _).unique (z.symm ▸ Related.zero π)

theorem homogeneous_back (t : Coeff π f f') (l : f'.IsHomogeneous m) :
    f.IsHomogeneous m := by
  intro i h
  exact l ((t i).ne h)

theorem frame_map (φ : K →+* L)
    (l : generated (axis K) (conic K) 11 (polynomial r)) :
    generated (axis L) (conic L) 11 (polynomial (MvPolynomial.map φ ∘ r)) := by
  obtain ⟨p,t,h⟩ := l
  refine ⟨_,t.map φ,?_⟩
  rw [← polynomial_map,h,change_map,MvPolynomial.map_map,MvPolynomial.map_map]
  have a : (MvPolynomial.map (σ:=Fin 2) φ).comp C = C.comp φ := by ext x; simp
  rw [a]
  simp [axis,conic,quadratic,map_ofNat]

theorem common_regular (o : Marked.Open x) (c : pairs x ≠ 0) : Along 1 (common x) := by
  have h : IsRelPrime (axis K) (finite x) := rel_axis
    (by rw [(endpoints_finite x).1]; exact c) (by rw [(endpoints_finite x).2]; exact one_ne_zero)
  apply Along.cancel ((rel_chart o).mul_right h)
  rw [Seam.common,map_mul,mul_div_cancel₀ _ (mul_ne_zero (inc_ne (chart_ne _)) (inc_ne (finite_ne _)))]
  rw [along_inc,pow_one]

end
end EPI.Incidence.Coble.Deform
