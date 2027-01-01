import BiranIIDenominators
import BiranIICountableChart
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.FractionRing

/-! Nonempty countable intersections on an integral affine variety, by
    adjoining countably many denominators to its finite set of generators. -/
namespace BiranII
open Cardinal
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
  [Algebra.FiniteType K A] {δ : Type*} [Countable δ]

variable (K) in
theorem countable_localize
    (a : δ → A) (ha : ∀ i, a i ≠ 0) :
    ∃ S : Subalgebra K (FractionRing A), Module.rank K S ≤ ℵ₀ ∧
    ∃ f : A →ₐ[K] S, ∀ i, IsUnit (f (a i)) := by
  let L := FractionRing A
  let e : A →ₐ[K] L := IsScalarTower.toAlgHom K A L
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType K A).out
  let t := (e '' (s : Set A)) ∪ Set.range (fun i => (e (a i))⁻¹)
  have ht : t.Countable := (s.countable_toSet.image e).union (Set.countable_range _)
  let S := Algebra.adjoin K t
  have h : Algebra.adjoin K (s : Set A) ≤ S.comap e := by
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_image_of_mem _ hx))
  have h' : ∀ x, e x ∈ S := fun x => h (show x ∈ Algebra.adjoin K (s : Set A) by
    rw [hs]; trivial)
  let f := e.codRestrict S h'
  refine ⟨S,countable_rank ht,f,fun i => ?_⟩
  let y : S := ⟨(e (a i))⁻¹,Algebra.subset_adjoin
    (Set.mem_union_right _ (Set.mem_range_self i))⟩
  have hn : e (a i) ≠ 0 := by
    change algebraMap A L (a i) ≠ 0
    intro h0
    exact ha i (IsFractionRing.injective A L (h0.trans (map_zero (algebraMap A L)).symm))
  exact IsUnit.of_mul_eq_one y (Subtype.ext (mul_inv_cancel₀ hn))

variable [Uncountable K] [IsAlgClosed K]

theorem affine_avoids :
    avoids (fun p : A →ₐ[K] K => p) δ := by
  intro a ha
  obtain ⟨S,hS,f,hf⟩ := countable_localize K a ha
  obtain ⟨q⟩ := countable_point hS
  exact ⟨q.comp f,fun i => ((hf i).map q).ne_zero⟩

theorem affine_separates (a : A) (h : ∀ p : A →ₐ[K] K, p a = 0) : a = 0 := by
  by_contra z
  obtain ⟨p,hp⟩ := affine_avoids (K := K) (fun _ : Unit => a) (fun _ => z)
  exact hp () (h p)

end
end BiranII
