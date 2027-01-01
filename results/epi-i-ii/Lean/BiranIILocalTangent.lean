import BiranIIComboDual

/-! Tangent uniqueness at every point of a principal open follows by
    restricting to the original surface. -/
namespace BiranII
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

theorem point_restrict (p : B →ₐ[K] K) (D : B →ₗ[K] K) (g : pointRule p D) :
    pointRule (p.comp (Algebra.algHom K A B))
      (D.comp (Algebra.algHom K A B).toLinearMap) := by
  intro s t
  change D (algebraMap A B (s*t)) =
    D (algebraMap A B s) * p (algebraMap A B t) +
    p (algebraMap A B s) * D (algebraMap A B t)
  rw [map_mul,g]

theorem local_tangent (c x y : A) [IsLocalization.Away c B]
    (dim : ∀ p : A →ₐ[K] K, dimensionTwo p)
    (D E : Module.End K B) (hD : derivationRule D) (hE : derivationRule E)
    (hx : D (algebraMap A B x) = 1) (hy : D (algebraMap A B y) = 0)
    (hz : E (algebraMap A B x) = 0) (ht : E (algebraMap A B y) = 1)
    (p : B →ₐ[K] K) : tangentTest p (algebraMap A B x) (algebraMap A B y) := by
  let f := Algebra.algHom K A B
  let q := p.comp f
  have s := dual_test p (algebraMap A B x) (algebraMap A B y) D E hD hE hx hy hz ht
  have z : Function.Surjective (tangentPair q x y) := by
    intro t
    obtain ⟨v,hv⟩ := s t
    exact ⟨⟨v.val.comp f.toLinearMap, point_restrict (A := A) p v.val v.property⟩,hv⟩
  intro δ h g k a
  have hg := dual_unique q (dim q) x y z _ (point_restrict (A := A) p δ h) g k
  have e : jetPoint p δ h = (TrivSqZeroExt.inlAlgHom K K K).comp p := by
    apply IsLocalization.algHom_ext (Submonoid.powers c)
    apply AlgHom.ext
    intro b
    exact TrivSqZeroExt.ext rfl (hg b)
  exact congrArg (fun H : B →ₐ[K] TrivSqZeroExt K K => (H a).snd) e

end
end BiranII
