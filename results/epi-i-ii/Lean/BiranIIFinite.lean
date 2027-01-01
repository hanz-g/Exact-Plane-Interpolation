import BiranIISeamLift

/-! A finite filtered linear series theorem with precisely the two inner tests
    and adjacent outer tests. The bound on the Euler characteristic comes
    from h²=0 in the geometric statement. -/
namespace BiranII
open Filter Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z] {k : ℕ} [FiniteDimensional K V] [FiniteDimensional K Z]

theorem min_kernel (F : V →ₗ[K] Z) {χ : ℤ} (hχ : χ ≤ (finrank K V : ℤ)) :
    max (χ - (finrank K Z : ℤ)) 0 ≤ (finrank K (ker F) : ℤ) := by
  have h := F.finrank_range_add_finrank_ker
  have e := (range F).finrank_le
  omega

omit [FiniteDimensional K V] in
theorem next_vanishing (U : V →ₗ[K] Lower K k) (H : V →ₗ[K] Layer K k) :
    finrank K (ker (H.domRestrict (ker U))) = finrank K (ker (U.prod H)) := by
  rw [ker_domRestrict, LinearMap.ker_prod]
  exact (Submodule.submoduleOfEquivInf (ker H) (ker U)).finrank_eq

theorem adjacent_filtered [CharZero K]
    (U : V →ₗ[K] Lower K k) (H : V →ₗ[K] Layer K k)
    (A : Lower K k →ₗ[K] Z) (B : Layer K k →ₗ[K] Z)
    {χ : ℤ} (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (finrank K Z) k)
    (hi : Function.Injective A) (hb : Function.Surjective (A.coprod B))
    (ho : (finrank K (ker U) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < finrank K Z → (finrank K (ker (U.prod H)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ a b t : K, ∃ ht : t ≠ 0,
      ∀ (j : Lower K k ≃ₗ[K] Lower K k) (W : K → V →ₗ[K] Z),
      (∀ x, W 0 x = B ((binaryMotion (k+1) a b t ht).symm (H x))) →
      (∀ x, polyPath (fun u => W u x)) →
      ∀ᶠ u : K in cofinite, (finrank K (ker (raw U (A.comp j.toLinearMap) W u)) : ℤ) =
        max (χ - (finrank K Z : ℤ)) 0 := by
  have hi' : finrank K (ker (topTrace A B)) = 0 := by
    rw [ker_eq_bot.mpr (topTrace_injective A B hi),finrank_bot]
  have ho'' : tri k < finrank K Z →
      (finrank K (ker (H.domRestrict (ker U))) : ℤ) = max (χ - tri (k+1)) 0 := by
    rw [next_vanishing]
    exact ho'
  obtain ⟨a,b,t,ht,central⟩ := adjacent_binary (H.domRestrict (ker U)) (topTrace A B)
    hc hi' (bubble_dimension A B hb) ho ho''
  refine ⟨a,b,t,ht,?_⟩
  intro j W hW h
  let g := binaryMotion (k+1) a b t ht
  change (finrank K (tangentMatch U H A B g) : ℤ) = _ at central
  refine (collision_seam U H A B g j W hW h).mono ?_
  intro u hu
  have lower := min_kernel (raw U (A.comp j.toLinearMap) W u) hχ
  omega

end
end BiranII
