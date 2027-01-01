import BiranIIActualReesProjection

/-! The genuine graded map between native Rees algebras induced by
restriction of the coefficient ring, and its identity/composition.
The map is coefficientwise, not a noncanonical choice from a pullback. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open Polynomial

universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

private theorem native_rees_coefficient_mem_pow (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map f ≤ J) {n : ℕ} {x : A} (hx : x ∈ I ^ n) : f x ∈ J ^ n := by
  have h₁ : f x ∈ (I ^ n).map f := Ideal.mem_map_of_mem f hx
  have h₂ : f x ∈ (I.map f) ^ n := (Ideal.map_pow f I n) ▸ h₁
  exact (pow_le_pow_left₀ bot_le h n) h₂

/-- Native polynomial coefficient map as a genuine graded ring map. -/
def nativeReesSectionGradedMap (f : A →+* B) {I : Ideal A} {J : Ideal B} (h : I.map f ≤ J) :
    reesAlgebra.grade I →+*ᵍ reesAlgebra.grade J where
  toRingHom := ((Polynomial.mapRingHom f).comp (reesAlgebra I).val.toRingHom).codRestrict
    (reesAlgebra J) fun x => by
      rw [mem_reesAlgebra_iff]
      intro n
      change ((x : A[X]).map f).coeff n ∈ J ^ n
      rw [Polynomial.coeff_map]
      exact native_rees_coefficient_mem_pow f h ((mem_reesAlgebra_iff I _).mp x.property n)
  map_mem := by
    intro n x hx
    obtain ⟨r,hr,hx'⟩ := reesAlgebra.mem_grade_iff.mp hx
    refine reesAlgebra.mem_grade_iff.mpr ⟨f r, native_rees_coefficient_mem_pow f h hr, ?_⟩
    change Polynomial.monomial n (f r) = (x : A[X]).map f
    exact (Polynomial.map_monomial (n := n) (a := r) f).symm.trans (congrArg (Polynomial.map f) hx')

theorem nativeReesSectionGradedMap_val (f : A →+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map f ≤ J) (x : reesAlgebra I) :
    (nativeReesSectionGradedMap f h x : B[X]) = (x : A[X]).map f := rfl

theorem nativeReesSectionGradedMap_id (I : Ideal A) (h : I.map (RingHom.id A) ≤ I) :
    nativeReesSectionGradedMap (RingHom.id A) h = GradedRingHom.id (reesAlgebra.grade I) := by
  apply GradedRingHom.ext
  intro x
  exact Subtype.ext ((show (x : A[X]).map (RingHom.id A) = x.val from Polynomial.map_id))

/-- Any restriction maps with the prescribed ideal containments compose
on nose as graded maps of the same Rees algebras. -/
theorem nativeReesSectionGradedMap_comp (f : A →+* B) (g : B →+* C)
    {I : Ideal A} {J : Ideal B} {L : Ideal C}
    (hf : I.map f ≤ J) (hg : J.map g ≤ L) (hgf : I.map (g.comp f) ≤ L) :
    (nativeReesSectionGradedMap g hg).comp (nativeReesSectionGradedMap f hf) =
      nativeReesSectionGradedMap (g.comp f) hgf := by
  apply GradedRingHom.ext
  intro x
  exact Subtype.ext (Polynomial.map_map f g (x : A[X]))

end EPIPaperI.CobleSecondBlowupChart
