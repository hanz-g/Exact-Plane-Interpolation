import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic.Ring

/-! The affine polynomial coordinates in the original plane after the
normalized degree-one form X₀+cX₁+c²X₂ is chosen as the line at infinity.
The explicit inverse shear preserves homogeneous degree. Thus this
literal dehomogenization is bijective from the original degree-d
homogeneous forms to the polynomials of degree at most d. It sends that
chosen form to one and both remaining actual coordinates to the two
affine variables. No ideal or marked point is replaced. -/
namespace BiranII.OriginalPlaneInfinityDehom
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

local notation "S" => MvPolynomial (Fin 3) k
local notation "AffPoly" => MvPolynomial (Fin 2) k

private def shearImages (a b : k) (j : Fin 3) : S :=
  if j = 0 then X 0 + C a * X 1 + C b * X 2 else X j

private def shearHom (a b : k) : S →ₐ[k] S :=
  MvPolynomial.aeval (shearImages k a b)

private theorem shear_X_zero (a b : k) :
    shearHom k a b (X 0) = X 0 + C a * X 1 + C b * X 2 := by
  rw [shearHom,aeval_X,shearImages,ite_eq_left rfl]

private theorem shear_X_ne (a b : k) {j : Fin 3} (hj : j ≠ 0) :
    shearHom k a b (X j) = X j := by
  rw [shearHom,aeval_X,shearImages,ite_eq_right hj]

private theorem shear_C (a b v : k) :
    shearHom k a b (C v) = C v := MvPolynomial.aeval_C _ _

private theorem shear_zero : shearHom k 0 0 = AlgHom.id k S := by
  apply MvPolynomial.algHom_ext
  intro j
  change shearHom k 0 0 (X j) = X j
  by_cases hj : j = 0
  · subst j
    simp only [shear_X_zero,map_zero,zero_mul,add_zero]
  · exact shear_X_ne k 0 0 hj

private theorem shear_comp (a b a' b' : k) :
    (shearHom k a b).comp (shearHom k a' b') = shearHom k (a+a') (b+b') := by
  apply MvPolynomial.algHom_ext
  intro j
  change shearHom k a b (shearHom k a' b' (X j)) = shearHom k (a+a') (b+b') (X j)
  by_cases hj : j = 0
  · subst j
    simp only [shear_X_zero,map_add,map_mul,shear_C,
      shear_X_ne k a b (show (1 : Fin 3) ≠ 0 by decide),
      shear_X_ne k a b (show (2 : Fin 3) ≠ 0 by decide)]
    ring
  · rw [shear_X_ne k a' b' hj,shear_X_ne k a b hj,shear_X_ne k (a+a') (b+b') hj]

private def shearEquiv (a b : k) : S ≃ₐ[k] S :=
  AlgEquiv.ofAlgHom (shearHom k a b) (shearHom k (-a) (-b))
    ((shear_comp k a b (-a) (-b)).trans (by simp only [add_neg_cancel,shear_zero]))
    ((shear_comp k (-a) (-b) a b).trans (by simp only [neg_add_cancel,shear_zero]))

private theorem shear_homogeneous (a b : k) {d : ℕ} {f : S}
    (hf : f.IsHomogeneous d) : (shearHom k a b f).IsHomogeneous d := by
  have hVar (j : Fin 3) : (shearImages k a b j).IsHomogeneous 1 := by
    by_cases hj : j = 0
    · rw [shearImages,ite_eq_left hj]
      exact ((isHomogeneous_X k (0 : Fin 3)).add
        (isHomogeneous_C_mul_X a (1 : Fin 3))).add (isHomogeneous_C_mul_X b (2 : Fin 3))
    · rw [shearImages,ite_eq_right hj]
      exact isHomogeneous_X k j
  change (MvPolynomial.aeval (shearImages k a b) f).IsHomogeneous d
  simpa only [one_mul] using hf.aeval (shearImages k a b) hVar

def originalPlaneInfinityDehom (c : k) : S →ₐ[k] AffPoly :=
  (TauCeti.dehomogenize (R := k) (0 : Fin 3)).comp
    (shearHom k (-c) (-(c^2)))

theorem actual_original_plane_infinity_dehom_line (c : k) :
    originalPlaneInfinityDehom k c (∑ j : Fin 3, c^j.val • X j) = 1 := by
  have hEq : shearHom k (-c) (-(c^2)) (∑ j : Fin 3, c^j.val • X j) = X 0 := by
    rw [Fin.sum_univ_three]
    change shearHom k (-c) (-(c^2))
      (c^0 • X 0 + c^1 • X 1 + c^2 • X 2) = X 0
    rw [pow_zero,one_smul,pow_one,map_add,map_add,map_smul,map_smul,
      shear_X_zero,shear_X_ne k (-c) (-(c^2)) (show (1 : Fin 3) ≠ 0 by decide),
      shear_X_ne k (-c) (-(c^2)) (show (2 : Fin 3) ≠ 0 by decide)]
    simp only [MvPolynomial.smul_eq_C_mul,map_neg]
    ring
  change TauCeti.dehomogenize (R := k) (0 : Fin 3)
    (shearHom k (-c) (-(c^2)) (∑ j : Fin 3, c^j.val • X j)) = 1
  rw [hEq,TauCeti.dehomogenize_X,Fin.insertNth_apply_same]

theorem actual_original_plane_infinity_dehom_succ (c : k) (i : Fin 2) :
    originalPlaneInfinityDehom k c (X i.succ) = X i := by
  change TauCeti.dehomogenize (R := k) (0 : Fin 3)
    (shearHom k (-c) (-(c^2)) (X i.succ)) = X i
  rw [shear_X_ne k (-c) (-(c^2)) (Fin.succ_ne_zero i),TauCeti.dehomogenize_X,
    ← Fin.succAbove_zero_apply,Fin.insertNth_apply_succAbove]

theorem actual_original_plane_infinity_dehom_bounded (c : k) (d : ℕ) (f : S)
    (hf : f.IsHomogeneous d) : (originalPlaneInfinityDehom k c f).totalDegree ≤ d := by
  change (TauCeti.dehomogenize (R := k) (0 : Fin 3) (shearHom k (-c) (-(c^2)) f)).totalDegree ≤ d
  exact (TauCeti.totalDegree_dehomogenize_le (0 : Fin 3) _).trans
    (shear_homogeneous k (-c) (-(c^2)) hf).totalDegree_le

theorem actual_original_plane_infinity_dehom_injOn (c : k) (d : ℕ)
    {f g : S} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hEq : originalPlaneInfinityDehom k c f = originalPlaneInfinityDehom k c g) : f = g := by
  apply (shearEquiv k (-c) (-(c^2))).injective
  change shearHom k (-c) (-(c^2)) f = shearHom k (-c) (-(c^2)) g
  exact TauCeti.dehomogenize_injOn (R := k) (0 : Fin 3) d
    (shear_homogeneous k (-c) (-(c^2)) hf)
    (shear_homogeneous k (-c) (-(c^2)) hg) hEq

theorem actual_original_plane_infinity_dehom_surj (c : k) (d : ℕ) (p : AffPoly)
    (hp : p.totalDegree ≤ d) :
    ∃ f : S, f.IsHomogeneous d ∧ originalPlaneInfinityDehom k c f = p := by
  obtain ⟨g,hg,h⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin 3) hp
  have hComp : (shearHom k (-c) (-(c^2))).comp (shearHom k c (c^2)) =
      AlgHom.id k S :=
    (shear_comp k (-c) (-(c^2)) c (c^2)).trans (by simp only [neg_add_cancel,shear_zero])
  have hEq : shearHom k (-c) (-(c^2)) (shearHom k c (c^2) g) = g := by
    exact DFunLike.congr_fun hComp g
  refine ⟨shearHom k c (c^2) g,shear_homogeneous k c (c^2) hg,?_⟩
  exact (congrArg (TauCeti.dehomogenize (R := k) (0 : Fin 3)) hEq).trans h

end
end BiranII.OriginalPlaneInfinityDehom
