import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.AlgebraicGeometry.FunctionField

/-! Algebraically independent coordinates on an actual locally
quasi-finite affine chart force the same actual marked field point
to land at the generic point. The native result that any proper
closed subset has image in a nonzero hypersurface gives the
contradiction. Passing through the actual open immersion gives the
generic point of the same integral parameter scheme. -/
namespace BiranII.NativeIndependentChartGenericPoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_independent_chart_generic_point
    {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u}
    {V : Scheme.{u}} [IsIntegral V] [IsAffine V]
    (π : V ⟶ Spec (.of (MvPolynomial ι k))) [LocallyQuasiFinite π]
    (q : Spec (.of K) ⟶ V) (a : ι → K) (ha : AlgebraicIndependent k a)
    (hQ : q ≫ π = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom)) :
    q (genericPoint (Spec (.of K))) = genericPoint V := by
  classical
  let x : V := q (genericPoint (Spec (.of K)))
  change x = genericPoint V
  by_contra hn
  have hZ : closure ({x} : Set V) ≠ Set.univ := by
    intro h
    have hx : IsGenericPoint x (Set.univ : Set V) := h
    exact hn (hx.eq (genericPoint_spec V))
  obtain ⟨f,hf,hfZ⟩ := π.exists_ne_zero_image_subset_zeroLocus isClosed_closure hZ
  have hMem : π x ∈ PrimeSpectrum.zeroLocus ({f} : Set (MvPolynomial ι k)) :=
    hfZ ⟨x,subset_closure (Set.mem_singleton x),rfl⟩
  have he : π x = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom)
      (genericPoint (Spec (.of K))) :=
    congrArg (fun m : Spec (.of K) ⟶ Spec (.of (MvPolynomial ι k)) =>
      m (genericPoint (Spec (.of K)))) hQ
  have hm := Set.singleton_subset_iff.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hMem)
  rw [he,Spec.map_apply,genericPoint_eq_bot_of_affine] at hm
  change (MvPolynomial.aeval a) f ∈ (⊥ : Ideal K) at hm
  have hz : (MvPolynomial.aeval a) f = 0 := Ideal.mem_bot.mp hm
  have hi : Function.Injective (MvPolynomial.aeval a) :=
    algebraicIndependent_iff_injective_aeval.mp ha
  exact hf (hi (hz.trans (map_zero _).symm))

theorem actual_native_independent_open_chart_generic_point
    {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u}
    {V : Scheme.{u}} [IsIntegral V] [IsAffine V]
    (π : V ⟶ Spec (.of (MvPolynomial ι k))) [LocallyQuasiFinite π]
    (q : Spec (.of K) ⟶ V) (a : ι → K) (ha : AlgebraicIndependent k a)
    (hQ : q ≫ π = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom))
    {T : Scheme.{u}} [IsIntegral T] (v : V ⟶ T) [IsOpenImmersion v] :
    (q ≫ v) (genericPoint (Spec (.of K))) = genericPoint T := by
  change v (q (genericPoint (Spec (.of K)))) = genericPoint T
  rw [actual_native_independent_chart_generic_point π q a ha hQ]
  exact genericPoint_eq_of_isOpenImmersion v

end
end BiranII.NativeIndependentChartGenericPoint
