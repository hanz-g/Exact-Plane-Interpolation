import EPIPaperICommonSymmetricPowers

/-! Linear coordinates for Sym^m of a two-element basis. The exact affine substitution of the plane tests is homogeneous in both vectors. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

def write (b : Module.Basis Bool A V) (m : ℕ) :
    (Fin (m+1) → A) ≃ₗ[A] homogeneousSubmodule A V m :=
  (monomials b m).equivFun.symm

def form {R : Type*} [CommRing R] (φ : A →+* R) (t x : R) (v : Fin (m+1) → A) : R :=
  ∑ i, φ (v i) * (x ^ i.val * t ^ (m-i.val))

theorem write_val (b : Module.Basis Bool A V) (v : Fin (m+1) → A) :
    (write b m v).val = form (algebraMap A (SymmetricAlgebra A V))
      (SymmetricAlgebra.ι A V (b false)) (SymmetricAlgebra.ι A V (b true)) v := by
  simp only [write,Module.Basis.equivFun_symm_apply,Submodule.coe_sum,
    Submodule.coe_smul,monomial,Algebra.smul_def,form]

theorem form_change {R : Type*} [CommRing R] (φ : A →+* R) (t x : R) (c z : A)
    (v : Fin (m+1) → A) :
    form φ t (φ c*x + t*φ z) v = form φ t x (shift c z v) := by
  have h : ∀ w : Fin (m/1+1) → A,
      (∑ i, φ (w i) * ((φ c*x + t*φ z)^i.val * t^(m-i.val))) =
      ∑ i, φ (shift c z w i) * (x^i.val * t^(m-i.val)) := by
    intro w
    have e := weighted_change (q:=1) x t (φ c) (φ z) (Nat.zero_lt_succ 0) m (φ ∘ w)
    simp only [weightedSum,LinearMap.coe_mk,AddHom.coe_mk,pow_one,one_mul,Function.comp_apply] at e
    simp_rw [map_shift]
    exact e
  rw [Nat.div_one] at h
  exact h v

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
