import EPI.EvenAugmented

/-! The extra coordinate in the augmented kernel is unique. The
projection back to the original domain has exactly the relaxed image. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [DecidableEq I] (A B : Finset (Odd q))

def forgetColumn : ker (augmented C q F A B) →ₗ[K] V :=
  (fst K V _).comp (ker (augmented C q F A B)).subtype

theorem column_injective : Function.Injective (forgetColumn C q F A B) := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,g⟩ e
  change x = x' at e
  subst x'
  have a := (aug_iff C q F A B x y).mp h
  have b := (aug_iff C q F A B x y').mp g
  have r := put_injective (U:=U) q B (neg_injective (a.2.symm.trans b.2))
  subst y'
  rfl

theorem column_range (x : V) :
    x ∈ range (forgetColumn C q F A B) ↔
      (∀ i : A, F i.val.val (q i.val.val).v.l x = 0) ∧
      x ∈ ker (relaxed (T C q F 0) (insertion q U) B) := by
  have e : x ∈ ker (relaxed (T C q F 0) (insertion q U) B) ↔
      T C q F 0 x ∈ range (putMany q U B) := by
    let y : Output q U := T C q F 0 x
    change (insertionSpace (insertion q U) B).mkQ y = 0 ↔ y ∈ range (putMany q U B)
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,put_range]
  rw [e]
  constructor
  · rintro ⟨⟨⟨x,z⟩,h⟩,rfl⟩
    obtain ⟨a,g⟩ := (aug_iff C q F A B x z).mp h
    exact ⟨a,-z,(map_neg _ z).trans g.symm⟩
  · rintro ⟨a,z,g⟩
    refine ⟨⟨(x,-z),(aug_iff C q F A B _ _).mpr ⟨a,?_⟩⟩,rfl⟩
    rw [map_neg,neg_neg,g]

theorem augmented_dim : finrank K (range (forgetColumn C q F A B)) =
    k (singlesMore C q F A B) q (jetsMore q F B) :=
  finrank_range_of_inj (column_injective C q F A B)

end Cluster

end
end EPI.Quartet
