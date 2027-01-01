import EPIPaperICommonSymmetricSaturatedSlope

/-! Substitution of homogeneous coordinates into any commutative algebra, including the Taylor polynomial ring -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V W : ModuleCat.{u} A}
open scoped Polynomial


variable {R : Type v} [CommRing R] [Algebra A R]

def substPair (b : Module.Basis Bool A V) (t x : R) : SymmetricAlgebra A V →ₐ[A] R :=
  SymmetricAlgebra.lift (b.constr A (fun i => if i then x else t))

theorem substPair_basis (b : Module.Basis Bool A V) (t x : R) (i : Bool) :
    substPair b t x (SymmetricAlgebra.ι A V (b i)) = if i then x else t := by
  rw [substPair,SymmetricAlgebra.lift_ι_apply,Module.Basis.constr_basis]

theorem substPair_value (b : Module.Basis Bool A V) (t x : R) (v : Fin (m+1) → A) :
    substPair b t x (write b m v).val = form (algebraMap A R) t x v := by
  simp only [write_val,form,map_sum,map_mul,map_pow,AlgHom.commutes,substPair_basis,
    Bool.false_eq_true,ite_false,ite_true]

theorem substPair_line (b : Module.Basis Bool A V) (t x : R) (r : A) :
    substPair b t x (SymmetricAlgebra.ι A V (b true - r • b false)) =
      x - algebraMap A R r * t := by
  rw [map_sub,map_smul,Algebra.smul_def,map_sub,map_mul,AlgHom.commutes,substPair_basis,
    substPair_basis]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
