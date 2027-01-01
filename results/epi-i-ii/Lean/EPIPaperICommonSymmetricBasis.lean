import EPIPaperICommonSymmetricQuotient

/-! A compatible basis on the middle module of any extension of two free lines. The lift of the quotient generator is an input. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

variable {D W : Type v} [AddCommGroup D] [Module A D] [AddCommGroup W] [Module A W]

def sumPair (x y : V) : (Bool → A) →ₗ[A] V where
  toFun f := f false • x + f true • y
  map_add' f g := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' r f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,smul_add]

theorem basis_of_row (j : D →ₗ[A] V) (q : V →ₗ[A] W) (hj : Function.Injective j)
    (h : Function.Exact j q) (e : D) (z : V)
    (a : Function.Bijective fun r : A => r • e)
    (b : Function.Bijective fun r : A => r • q z) :
    ∃ B : Module.Basis Bool A V, B false = j e ∧ B true = z := by
  have eq (f : Bool → A) : q (sumPair (j e) z f) = f true • q z := by
    change q (f false • j e + f true • z) = _
    rw [map_add,map_smul,map_smul,(h (j e)).mpr ⟨e,rfl⟩,smul_zero,zero_add]
  have bij : Function.Bijective (sumPair (A:=A) (j e) z) := by
    constructor
    · intro f g hfg
      have ht : f true = g true := b.1 ((eq f).symm.trans ((congrArg q hfg).trans (eq g)))
      change f false • j e + f true • z = g false • j e + g true • z at hfg
      rw [ht,add_left_inj,← map_smul,← map_smul] at hfg
      funext i
      cases i
      · exact a.1 (hj hfg)
      exact ht
    intro v
    obtain ⟨l,hl⟩ := b.2 (q v)
    change l • q z = q v at hl
    have u : q (v - l • z) = 0 := by rw [map_sub,map_smul,hl,sub_self]
    obtain ⟨x,hx⟩ := (h _).mp u
    obtain ⟨d,rfl⟩ := a.2 x
    rw [map_smul] at hx
    exact ⟨fun i => if i then l else d,eq_sub_iff_add_eq.mp hx⟩
  let t := LinearEquiv.ofBijective _ bij
  refine ⟨(Pi.basisFun A Bool).map t,?_,?_⟩
  · change sumPair (A:=A) (j e) z _ = _
    simp [sumPair,Pi.basisFun_apply]
  change sumPair (A:=A) (j e) z _ = _
  simp [sumPair,Pi.basisFun_apply]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
