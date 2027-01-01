import EPIOneMarkedReesPrincipalWeightedKernel

/-! The actual pushforward of the weighted ideal on the one-mark Rees scheme to
its fixed affine base. Since D(1) is the whole affine base, affine ideal-sheaf
extensionality needs only the already proved m-weighted global readback. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections.Principal
noncomputable section
variable {K : Type*} [Field K]

def baseWeightedIdeal (p : K × K) (m : ℕ) : (BaseScheme K).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((markedIdeal p ^ m).map (Scheme.ΓSpecIso (CommRingCat.of (R K))).inv.hom)

theorem actual_weighted_pushforward_top_kernel (p : K × K) (m : ℕ) :
    RingHom.ker ((weightedIdealSheaf p m).subschemeι ≫ (projection p)).appTop.hom =
      (markedIdeal p ^ m).map (Scheme.ΓSpecIso (CommRingCat.of (R K))).inv.hom := by
  let G : CommRingCat.of (R K) ≅ Γ(BaseScheme K, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (R K))).symm
  have hG : Function.Bijective G.hom.hom := ConcreteCategory.bijective_of_isIso G.hom
  rw [Scheme.Hom.comp_appTop]
  ext s
  obtain ⟨t, rfl⟩ := hG.2 s
  change topCoeff p t ∈ (weightedIdealSheaf p m).sections ⊤ ↔
    G.hom.hom t ∈ (markedIdeal p ^ m).map G.hom.hom
  constructor
  · intro ht
    obtain ⟨u, hu, _⟩ := (actual_topIdeal_unique_base p m (topCoeff p t)).mp ht
    have e : u = t := (topCoeff_bijective p).1 hu.2
    exact Ideal.mem_map_of_mem _ (e ▸ hu.1)
  · intro ht
    obtain ⟨u, hu⟩ := (Ideal.mem_map_iff_of_surjective G.hom.hom hG.2).mp ht
    have e : u = t := hG.1 hu.2
    exact topCoeff_mem_weighted p m t (e ▸ hu.1)

/-- Equality in the actual base scheme's type of quasi-coherent ideal sheaves, using
the canonical Mathlib pushforward `IdealSheafData.map`. -/
theorem actual_weighted_ideal_pushforward (p : K × K) (m : ℕ) :
    (weightedIdealSheaf p m).map (projection p) = baseWeightedIdeal p m := by
  unfold Scheme.IdealSheafData.map baseWeightedIdeal
  rw [Scheme.ker_of_isAffine, actual_weighted_pushforward_top_kernel]

end
end EPIOneMarkedRees.IdealSections.Principal
