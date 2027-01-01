import EPINativeSymmetricLineWeightedCoefficients
import EPINativeSymmetricLineGlobalFilteredDivision
import EPIPaperIJetFlagQuotients

/-! Index the actual homogeneous monomials by quotient degree. False denotes the distinguished vector, true the lift of a quotient frame. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

theorem length (s : Multiset Bool) :
    s.count true + s.count false = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t h => cases a <;> simp <;> omega

def index (m : ℕ) : Sym Bool m ≃ Fin (m+1) where
  toFun s := ⟨(s : Multiset Bool).count true,
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq Sym.card_coe)⟩
  invFun i := ⟨Multiset.replicate i.val true + Multiset.replicate (m-i.val) false,by
    simp only [Multiset.card_add,Multiset.card_replicate]
    omega⟩
  left_inv s := by
    have h := length (s : Multiset Bool)
    rw [Sym.card_coe] at h
    apply Sym.ext
    rw [Multiset.ext]
    intro j
    change Multiset.count j (Multiset.replicate _ true + Multiset.replicate _ false) = _
    cases j <;> simp [Multiset.count_replicate]
    omega
  right_inv i := by
    apply Fin.ext
    change Multiset.count true (Multiset.replicate i.val true + Multiset.replicate (m-i.val) false) = i.val
    simp [Multiset.count_replicate]

def monomials (b : Module.Basis Bool A V) (m : ℕ) :
    Module.Basis (Fin (m+1)) A (homogeneousSubmodule A V m) :=
  (b.symmetricAlgebraHomogeneous m).reindex (index m)

theorem monomial (b : Module.Basis Bool A V) (i : Fin (m+1)) :
    (monomials b m i).val =
      SymmetricAlgebra.ι A V (b true) ^ i.val * SymmetricAlgebra.ι A V (b false) ^ (m-i.val) := by
  rw [monomials,Module.Basis.reindex_apply,Module.Basis.coe_symmetricAlgebraHomogeneous_apply]
  rw [show (((index m).symm i : Sym Bool m) : Multiset Bool) =
    Multiset.replicate i.val true + Multiset.replicate (m-i.val) false from rfl]
  simp only [Multiset.map_add,Multiset.prod_add,
    Multiset.map_replicate,Multiset.prod_replicate]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
