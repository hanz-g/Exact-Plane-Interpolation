import EPIPaperIMovingCancellation
import EPI.TailLinked

/-! Put the two losses on different sides of the maximum. No assumption of zero defect, equality of kernels, or dimension of the target is needed. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

variable {S : Type*} [AddCommGroup S] [Module K S]
    [FiniteDimensional K V] (f : V →ₗ[K] H) (g : V →ₗ[K] S) (B : Submodule K S)

def survives := range (f.domRestrict (B.comap g))

instance : FiniteDimensional K (survives f g B) := by
  unfold survives
  infer_instance

def matching (U : Submodule K H) : Submodule K V := U.comap f ⊓ B.comap g

theorem linked_loss [FiniteDimensional K B] (U : Submodule K H) {b c : ℕ}
    (r : min (finrank K (survives f g B)) e + b ≤
      finrank K ((survives f g B).map U.mkQ) + c) :
    finrank K (matching f g B U) + b ≤
      max (finrank K (ker f) + c) (finrank K (ker g) + finrank K B + c - e) := by
  let R := B.comap g
  let p := f.domRestrict R
  let q := U.mkQ.comp p
  let y := Submodule.inclusion (show matching f g B U ≤ R from inf_le_right)
  let z := y.codRestrict (ker q) (by
    intro v
    change U.mkQ (f v.val) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact v.property.1)
  have i : Function.Injective z := fun _ _ h => Subtype.ext (congrArg (fun a => a.val.val) h)
  have m := LinearMap.finrank_le_finrank_of_injective i
  have d := p.finrank_range_add_finrank_ker
  have w := q.finrank_range_add_finrank_ker
  have j : finrank K (ker p) ≤ finrank K (ker f) := EPI.Tail.ker_restrict_le f R
  have a : finrank K R ≤ finrank K (ker g) + finrank K B := EPI.Tail.slow_preimage g B
  change min (finrank K (range p)) e + b ≤ finrank K ((range p).map U.mkQ) + c at r
  rw [← LinearMap.range_comp] at r
  change min (finrank K (range p)) e + b ≤ finrank K (range q) + c at r
  omega

end
end EPI.MovingZero
