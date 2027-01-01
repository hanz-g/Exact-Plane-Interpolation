import EPI.NormalDimensions

/-! Two linear algebra facts. A bilinear test separating the finite side realizes every covector. If it factors through a space of the required dimension, the resulting pairing is perfect. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open Module
variable {K V W T : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]

theorem onto_dual [FiniteDimensional K W] {b : V →ₗ[K] Dual K W}
    (h : ∀ y : W, (∀ x : V, b x y = 0) → y = 0) : Function.Surjective b := by
  apply LinearMap.dualMap_injective_iff.mp
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro f v
  obtain ⟨y,rfl⟩ := (evalEquiv K W).surjective f
  have r : y = 0 := by
    apply h
    intro x
    exact DFunLike.congr_fun v x
  rw [r,map_zero]

theorem factor_map {b : V →ₗ[K] W} {a : V →ₗ[K] T}
    (h : ∀ x, a x = 0 → b x = 0) : ∃ g : T →ₗ[K] W, ∀ x, g (a x) = b x := by
  obtain ⟨s,y⟩ := LinearMap.exists_rightInverse_of_surjective a.rangeRestrict
    (LinearMap.range_rangeRestrict a)
  obtain ⟨g,k⟩ := LinearMap.exists_extend (b.comp s)
  refine ⟨g,fun x => ?_⟩
  have r := DFunLike.congr_fun y (a.rangeRestrict x)
  have l : a (s (a.rangeRestrict x)) = a x := congrArg Subtype.val r
  have p := h (s (a.rangeRestrict x) - x) (by rw [map_sub,l,sub_self])
  rw [map_sub,sub_eq_zero] at p
  exact (DFunLike.congr_fun k (a.rangeRestrict x)).trans p

theorem perfect [FiniteDimensional K T] [FiniteDimensional K W] {b : V →ₗ[K] W}
    {a : V →ₗ[K] T} (h : ∀ x, a x = 0 → b x = 0)
    (s : Function.Surjective b) (d : finrank K T = finrank K W) :
    ∃ g : T ≃ₗ[K] W, ∀ x, g (a x) = b x := by
  obtain ⟨g,k⟩ := factor_map h
  have t : Function.Surjective g := by
    intro w
    obtain ⟨x,rfl⟩ := s w
    exact ⟨_,k x⟩
  exact ⟨LinearEquiv.ofBijective g ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    d).mpr t,t⟩,k⟩

end
end EPI.Incidence.Coble.Normal
