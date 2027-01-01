import EPIMarkedBoundarySplitting
import EPI.TransverseTangent

/-! Full linear coordinates after fixing any four of the ten marks.
The last two factors are the actual boundary values. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet Module
universe u v w
variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]
    {V : Type w} [AddCommGroup V] [Module K V]
    {p : Ten → K × K} {f s : R K}

private theorem coordinates (J : U →ₗ[K] V) [FiniteDimensional K U]
    (o : Function.Surjective J) (m : finrank K (LinearMap.ker J) = 1) :
    ∃ e : U ≃ₗ[K] K × V, ∀ z, (e z).2 = J z := by
  let i : K ≃ₗ[K] LinearMap.ker J :=
    LinearEquiv.ofFinrankEq _ _ ((finrank_self K).trans m.symm)
  obtain ⟨r,t⟩ := J.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr o)
  have n (b : V) : J (r b) = b := DFunLike.congr_fun t b
  let l := (LinearMap.ker J).subtype.comp i.toLinearMap
  let F := l.coprod r
  have j (z : K × V) : J (F z) = z.2 := by
    change J ((i z.1).val + r z.2) = _
    rw [map_add,LinearMap.mem_ker.mp (i z.1).property,n,zero_add]
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have e : b = d := (j (a,b)).symm.trans ((congrArg J h).trans (j (c,d)))
      subst d
      change (i a).val + r b = (i c).val + r b at h
      exact Prod.ext (i.injective (Subtype.ext (add_right_cancel h))) rfl
    · intro z
      have x : z - r (J z) ∈ LinearMap.ker J := by
        rw [LinearMap.mem_ker,map_sub,n,sub_self]
      obtain ⟨a,h⟩ := i.surjective ⟨_,x⟩
      refine ⟨(a,J z),?_⟩
      change (i a).val + r (J z) = z
      rw [h]
      exact sub_add_cancel _ _
  let e := LinearEquiv.ofBijective F bij
  exact ⟨e.symm,fun z => (j (e.symm z)).symm.trans (congrArg J (e.apply_symm_apply z))⟩

theorem frame_coordinates (τ : Fin 4 ↪ Ten)
    (o : Function.Surjective (sliced p f s τ))
    (m : finrank K (LinearMap.ker (sliced p f s τ)) = 1)
    {x : LocalData K →ₗ[K] U} {y : LocalData K →ₗ[K] V}
    (g : U ≃ₗ[K] Coker p fast) (h : V ≃ₗ[K] Coker p slow)
    (gx : ∀ z, g (x z) = obstruction p fast z)
    (hy : ∀ z, h (y z) = obstruction p slow z) :
    ∃ e : Slice K τ ≃ₗ[K] K × U × V, ∀ z, (e z).2 = simultaneous f s x y z.val := by
  obtain ⟨a,t⟩ := coordinates (sliced p f s τ) o m
  let b := g.prodCongr h
  refine ⟨a.trans ((LinearEquiv.refl K K).prodCongr b.symm),fun z => ?_⟩
  change b.symm (a z).2 = _
  exact b.symm_apply_eq.mpr ((t z).trans (Prod.ext (gx (velocityData f z.val)).symm
    (hy (velocityData s z.val)).symm))

end
end EPI.Incidence.Coble.Transverse
