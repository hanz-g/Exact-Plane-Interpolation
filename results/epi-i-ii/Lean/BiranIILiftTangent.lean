import BiranIIResidueFamily

/-! Global lifting of tangent vectors at a chosen point. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  (p : A →ₐ[K] K) (δ : A →ₗ[K] K)

def residueTangentFamily (h : pointRule p δ) : A →ₐ[K] (residueFamily p).range :=
  ((AlgHom.id K A).prod (jetPoint p δ h)).codRestrict _ (by
    intro s
    refine ⟨(s,algebraMap K A (δ s)),?_⟩
    apply Prod.ext
    · rfl
    apply TrivSqZeroExt.ext
    · rfl
    exact p.commutes _)

theorem lift_tangent (sm : smoothLift K A) (h : pointRule p δ) :
    ∃ D : Module.End K A, derivationRule D ∧ ∀ t, p (D t) = δ t := by
  obtain ⟨f,hf⟩ := sm (B := TrivSqZeroExt A A) (C := ↥(residueFamily p).range)
    (residueFamily p).rangeRestrict
    (residueFamily p).rangeRestrict_surjective (family_nil p) (residueTangentFamily p δ h)
  have g (s : A) : (f s).fst = s := congrArg Prod.fst (congrArg Subtype.val (hf s))
  refine ⟨firstCoefficient f,?_,?_⟩
  · intro s t
    change (f (s*t)).snd = (f s).snd*t + s*(f t).snd
    rw [map_mul]
    change (f s).fst * (f t).snd + (f s).snd * (f t).fst = _
    rw [g,g,add_comm]
  intro t
  exact congrArg (fun v : ↥(residueFamily p).range => v.val.2.snd) (hf t)
end
end BiranII
