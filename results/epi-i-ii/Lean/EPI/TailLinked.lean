import EPI.TailDefinitions

/-! I §3 linked comparison on the single divided limit. Arbitrary vector spaces and field, without maximal-rank notation. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap

variable {K V S F X : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S]
    [AddCommGroup F] [Module K F]
    [AddCommGroup X] [Module K X]

theorem ker_restrict_le (f : V →ₗ[K] F) (U : Submodule K V) :
    finrank K (ker (f.domRestrict U)) ≤ finrank K (ker f) := by
  let e := U.subtype.comp (ker (f.domRestrict U)).subtype
  let t := e.codRestrict (ker f) (fun x => show f (x.val.val) = 0 from x.property)
  have u : Function.Injective t := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : ker f => a.val) h))
  exact LinearMap.finrank_le_finrank_of_injective u

theorem slow_preimage (f : V →ₗ[K] S) (B : Submodule K S) [FiniteDimensional K B] :
    finrank K (B.comap f) ≤ finrank K (ker f) + finrank K B := by
  have r := (f.domRestrict (B.comap f)).finrank_range_add_finrank_ker
  have g : range (f.domRestrict (B.comap f)) ≤ B := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have := Submodule.finrank_mono g
  have := ker_restrict_le f (B.comap f)
  omega

theorem linked_bound (x : X →ₗ[K] V) (f : V →ₗ[K] F) (g : V →ₗ[K] S)
    (U : Submodule K F) (B : Submodule K S) [FiniteDimensional K B]
    (t : Function.Injective x) (u : ∀ v, f (x v) ∈ U) (b : ∀ v, g (x v) ∈ B)
    {ef es ts : ℤ} (w : (finrank K B:ℤ) ≤ ts-es)
    (r : min (finrank K (range (f.domRestrict (B.comap g))):ℤ) ef ≤
      finrank K (range (U.mkQ.comp (f.domRestrict (B.comap g))))) :
    (finrank K X:ℤ) ≤ max (finrank K (ker f):ℤ) ((finrank K (ker g):ℤ)+ts-(ef+es)) := by
  let R := B.comap g
  let y := x.codRestrict R b
  let p := f.domRestrict R
  let q := U.mkQ.comp p
  let z := y.codRestrict (ker q) (by
    intro v
    change U.mkQ (f (x v)) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact u v)
  have i : Function.Injective z := fun _ _ h => t (congrArg (fun a => a.val.val) h)
  have m := LinearMap.finrank_le_finrank_of_injective i
  have d := p.finrank_range_add_finrank_ker
  have e := q.finrank_range_add_finrank_ker
  have j := ker_restrict_le f R
  have a := slow_preimage g B
  change min (finrank K (range p):ℤ) ef ≤ finrank K (range q) at r
  change finrank K (ker p) ≤ _ at j
  change finrank K R ≤ _ at a
  omega

end
end EPI.Tail
