import EPIActualNativeRegularIdealPullbackAtlases

/-! A regular-principal ideal pulled to the same integral scheme is
still a regular ideal module when one actual source point lies outside
its support. This gives the exact inclusion-compatible pullback
comparison without requiring flatness of the closed restriction. -/
namespace BiranII.NativeIntegralRegularIdealPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_comap_regular_element_on_nonempty_affine
    {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hOff : ∃ x : X, f x ∉ I.support) (V : X.affineOpens) [hV : Nonempty V.val] :
    ∃ b : Γ(X,V.val), IsRegular b ∧ b ∈ (I.comap f).ideal V := by
  classical
  let D := I.comap f
  obtain ⟨x,hx⟩ := hOff
  have hx' : x ∉ D.support := by
    change x ∉ (I.comap f).support
    rw [I.support_comap f]
    exact hx
  have hηOff : genericPoint X ∈ (D.support : Set X)ᶜ :=
    ((genericPoint_spec X).mem_open_set_iff D.support.isClosed.isOpen_compl).mpr
      ⟨x,Set.mem_univ x,hx'⟩
  have hηV : genericPoint X ∈ V.val :=
    ((genericPoint_spec X).mem_open_set_iff V.val.isOpen).mpr (by
      simpa using hV)
  let _ : IsDomain Γ(X,V.val) := IsIntegral.component_integral V.val
  by_contra hn
  apply hηOff
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem (I := D) (U := V) hηV).mpr
  apply (X.mem_zeroLocus_iff (U := V.val) ((D.ideal V : Ideal Γ(X,V.val)) : Set Γ(X,V.val)) (genericPoint X)).mpr
  intro b hb hηb
  have hb0 : b ≠ 0 := by
    intro he
    subst b
    simp only [Scheme.basicOpen_zero,Opens.mem_bot] at hηb
  exact hn ⟨b,IsRegular.of_ne_zero hb0,hb⟩

theorem actual_native_integral_regular_ideal_pullback
    {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hOff : ∃ x : X, f x ∉ I.support) :
    ∃ e : (pullback f).obj I.sheaf ≅ (I.comap f).sheaf,
      e.hom ≫ (I.comap f).sheafι = nativePulledIncludedIdeal f I := by
  apply exists_native_pullback_regular_ideal_iso f I
  intro T x
  obtain ⟨U,hu,a,ha,he⟩ := hI (f x.val)
  have hx : x.val ∈ T ⊓ (f ⁻¹ᵁ U.val) :=
    ⟨x.property,(Scheme.Hom.mem_preimage f).mpr hu⟩
  obtain ⟨V,hVa,hV,hVQ⟩ := exists_isAffineOpen_mem_and_subset hx
  let V' : X.affineOpens := ⟨V,hVa⟩
  have hVT : V'.val ≤ T ⊓ (f ⁻¹ᵁ U.val) := hVQ
  let _ : Nonempty V'.val := ⟨⟨x.val,hV⟩⟩
  obtain ⟨b,hb,hbI⟩ := actual_native_comap_regular_element_on_nonempty_affine f I hOff V'
  exact ⟨U,V',hVT.trans inf_le_left,hV,hVT.trans inf_le_right,a,b,ha,he,hb,hbI⟩

end
end BiranII.NativeIntegralRegularIdealPullback
