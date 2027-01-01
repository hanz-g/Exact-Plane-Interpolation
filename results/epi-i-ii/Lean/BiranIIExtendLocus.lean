import BiranIIClearCoordinates

/-! A nonempty principal open on the localized chart contains
    a nonempty principal open of the full chart. -/
namespace BiranII
open MvPolynomial
noncomputable section
universe u
variable {K A : Type u} {ι : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
  (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

theorem extend_locus (c : A) [IsLocalization.Away c B]
    (Q : (ι → A →ₐ[K] K) → Prop)
    (h : principalOn (chartEval id) (fun q : ι → B →ₐ[K] K => Q (contractPoint A ∘ q))) :
    principalOn (chartEval id) Q := by
  obtain ⟨P,⟨q,hq⟩,hp⟩ := h
  obtain ⟨D,N,hD⟩ := clear_coordinate c P
  refine ⟨N * ∏ i, X (i,c),⟨contractPoint A ∘ q,?_⟩,?_⟩
  · rw [map_mul,map_prod,← (hD q).2]
    exact mul_ne_zero (mul_ne_zero hq (hD q).1) (Finset.prod_ne_zero_iff.mpr
      fun i _ => by rw [chart_eval_x]; exact contract_nonzero c (q i))
  intro p h
  rw [map_mul,map_prod] at h
  have hc (i : ι) : p i c ≠ 0 := by
    have e := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)
    rw [chart_eval_x] at e
    exact e
  choose x hx using fun i => open_select B c (p i) (hc i)
  have e : contractPoint A ∘ x = p := funext hx
  rw [← e] at h ⊢
  apply hp
  have hn := left_ne_zero_of_mul h
  rw [← (hD x).2] at hn
  exact left_ne_zero_of_mul hn
end
end BiranII
