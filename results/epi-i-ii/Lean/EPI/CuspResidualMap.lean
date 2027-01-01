import EPI.CuspExclusion

/-! The branch residual is a linear map. In plane degree at most five no nonzero form vanishes on the image, so the map is injective. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

open Module

def residualRelation (x : Point K) (d m n : ℕ) (f : R K) (q : H 2 K) :=
  ∃ F : H 3 K, F.IsHomogeneous d ∧ affine F = f ∧
    pull x F = axis K ^ m * finite x ^ n * q

theorem residualRelation.unique {q u : H 2 K} (h : residualRelation x d m n f q)
    (b : residualRelation x d m n f u) : q = u := by
  obtain ⟨F,t,rfl,l⟩ := h
  obtain ⟨G,a,e,p⟩ := b
  rw [affine_unique a t e] at p
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (axis_nonzero _))
    (pow_ne_zero _ (finite_ne _))) (l.symm.trans p)

theorem residualRelation.add {q u : H 2 K} {g : R K}
    (h : residualRelation x d m n f q) (b : residualRelation x d m n g u) :
    residualRelation x d m n (f+g) (q+u) := by
  obtain ⟨F,t,rfl,l⟩ := h
  obtain ⟨G,a,rfl,p⟩ := b
  exact ⟨F+G,t.add a,map_add _ _ _,by rw [map_add,l,p,mul_add]⟩

theorem residualRelation.scale {q : H 2 K} (h : residualRelation x d m n f q)
    (c : K) : residualRelation x d m n (c • f) (c • q) := by
  obtain ⟨F,t,rfl,l⟩ := h
  refine ⟨c • F,?_,map_smul _ _ _,by rw [map_smul,l,mul_smul_comm]⟩
  exact (forms K 3 d).smul_mem c t

theorem residual_linear (e : FieldOfDefinition →+* K) (l : 6*d = 2*m+18*n+r) :
    ∃ B : sections (site (point e)) (systemClass d m n) →ₗ[K] forms K 2 r,
      ∀ f, residualRelation (point e) d m n f.val (B f).val := by
  have a (f : sections (site (point e)) (systemClass d m n)) :
      ∃ q : forms K 2 r, residualRelation (point e) d m n f.val q.val := by
    obtain ⟨F,h,t⟩ := form_of_mem f.property
    obtain ⟨q,w,b⟩ := residual_binary e h (t.symm ▸ f.property) l
    exact ⟨⟨q,w⟩,F,h,t,b⟩
  choose q b using a
  exact ⟨⟨⟨q,fun f g => Subtype.ext ((b (f+g)).unique ((b f).add (b g)))⟩,
    fun c f => Subtype.ext ((b (c • f)).unique ((b f).scale c))⟩,b⟩

theorem residual_injective [CharZero K] {B : sections (site (point e))
    (systemClass d m n) →ₗ[K] forms K 2 r} (s : d ≤ 5)
    (t : ∀ f, residualRelation (point e) d m n f.val (B f).val) :
    Function.Injective B := by
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro f h
  obtain ⟨F,l,b,a⟩ := t f
  rw [h,Submodule.coe_zero,mul_zero] at a
  rw [noFive (opens e) (point_solves e) l s a,map_zero] at b
  exact Subtype.ext b.symm

end
end EPI.Incidence.Coble.Cusp
