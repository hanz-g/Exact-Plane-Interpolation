import EPIPaperICommonSymmetricAffineRationalOpens

/-! A homogeneous equation for the noninjectivity locus of a linear family in equal dimensions -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}
variable {σ : Type}
open scoped Topology

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module


section
/-! The determinant of a square matrix of linear forms is homogeneous in all dimensions -/
namespace AffineParameters

theorem form [Fintype σ] (l : (σ → K) →ₗ[K] K) :
    ∃ p : MvPolynomial σ K, p.IsHomogeneous 1 ∧ ∀ t, MvPolynomial.eval t p = l t := by
  classical
  let e : σ → σ → K := fun i => Pi.single i (1 : K)
  refine ⟨∑ i, MvPolynomial.C (l (e i)) * MvPolynomial.X i,?_,?_⟩
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      (MvPolynomial.isHomogeneous_X K i).C_mul _
  intro t
  have m : ∑ i, t i • e i = t := by
    ext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [map_sum]
  calc
    _ = ∑ i, l (t i • e i) := Finset.sum_congr rfl fun i _ => by
      rw [map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,l.map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [← map_sum,m]

theorem det_forms {n : ℕ} (L : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (h : ∀ i j, (L i j).IsHomogeneous 1) : L.det.IsHomogeneous n := by
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro w _
  have g := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => L (w i) i) (fun _ => 1)
    (fun i _ => h _ _)
  have c := g.C_mul ((↑(Equiv.Perm.sign w) : ℤ) : K)
  simpa only [map_intCast,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    using c
end AffineParameters
end

section
/-! Injectivity in equal dimensions is a determinant condition in any two bases -/
namespace AffineParameters

theorem nonsingular {n : ℕ} (b : Basis (Fin n) K A) (c : Basis (Fin n) K B)
    (f : A →ₗ[K] B) :
    Function.Injective f ↔ (LinearMap.toMatrix b c f).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  let M := LinearMap.toMatrix b c f
  have e (x : A) : M.mulVec (b.equivFun x) = c.equivFun (f x) :=
    LinearMap.toMatrix_mulVec_repr b c f x
  constructor
  · intro h x y s
    obtain ⟨u,rfl⟩ := b.equivFun.surjective x
    obtain ⟨v,rfl⟩ := b.equivFun.surjective y
    exact congrArg b.equivFun (h (c.equivFun.injective ((e u).symm.trans (s.trans (e v)))))
  intro h x y t
  exact b.equivFun.injective (h ((e x).trans ((congrArg c.equivFun t).trans (e y).symm)))
end AffineParameters
end

section
/-! The homogeneous determinant of a linear family detects its noninjective members -/
namespace AffineParameters

theorem determinant [Fintype σ] {n : ℕ}
    (b : Basis (Fin n) K A) (c : Basis (Fin n) K B)
    (F : (σ → K) →ₗ[K] A →ₗ[K] B) :
    ∃ p : MvPolynomial σ K, p.IsHomogeneous n ∧
      ∀ t, Function.Injective (F t) ↔ MvPolynomial.eval t p ≠ 0 := by
  let L := (LinearMap.toMatrix b c).toLinearMap.comp F
  let f : Fin n → Fin n → ((σ → K) →ₗ[K] K) := fun i j => {
    toFun := fun t => L t i j
    map_add' := fun x y => by rw [map_add];rfl
    map_smul' := fun a x => by rw [L.map_smul];rfl }
  choose r h e using fun i j => form (f i j)
  let M := Matrix.of r
  refine ⟨M.det,det_forms M h,?_⟩
  intro t
  have u : M.map (MvPolynomial.eval t) = LinearMap.toMatrix b c (F t) := by
    ext i j
    exact e i j t
  rw [RingHom.map_det]
  change _ ↔ (M.map (MvPolynomial.eval t)).det ≠ 0
  rw [u]
  exact nonsingular b c _
end AffineParameters
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
