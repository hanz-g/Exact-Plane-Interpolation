import EPIActualClosedFlagWeightedPair

/-! Principal ideals on an actual integral scheme are Cartier as soon
as a single nonempty affine has one nonzero section of that ideal.
A nonempty test map with regular-principal inverse image provides
such a witness using the actual pullback coefficient, not flatness. -/
noncomputable section
namespace EPI.ActualIntegralPrincipalAtlasRegular
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open EPI.ActualRegularPrincipalClosedAffine EPI.ActualClosedFlagWeightedPair
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_integral_principal_atlas_regular_from_nonzero
    {Y : Scheme.{u}} [IsIntegral Y] (J : Y.IdealSheafData)
    (hJ : PrincipalAffineAroundEveryPoint J) (B : Y.affineOpens)
    (x : B.val) (b : Γ(Y,B.val)) (hb : b ≠ 0) (hbJ : b ∈ J.ideal B) :
    RegularPrincipalAroundEveryPoint J := by
  intro y
  obtain ⟨A,hA,a,ha⟩ := hJ y
  have hDense : Dense (B.val : Set Y) := B.val.isOpen.dense ⟨x.val,x.property⟩
  obtain ⟨w,hw⟩ := hDense.inter_open_nonempty A.val A.val.isOpen ⟨y,hA⟩
  have hw' : w ∈ A.val ⊓ B.val := hw
  obtain ⟨C,hCa,hC,hCAB⟩ := exists_isAffineOpen_mem_and_subset hw'
  let D : Y.affineOpens := ⟨C,hCa⟩
  have hDA : D.val ≤ A.val := hCAB.trans inf_le_left
  have hDB : D.val ≤ B.val := hCAB.trans inf_le_right
  let f := Y.presheaf.map (homOfLE hDA).op
  let g := Y.presheaf.map (homOfLE hDB).op
  let _ : Nonempty D.val := ⟨⟨w,hC⟩⟩
  let _ : Nonempty A.val := ⟨⟨y,hA⟩⟩
  let _ : IsDomain Γ(Y,A.val) := inferInstance
  have hF : J.ideal D = Ideal.span (Set.singleton (f a)) :=
    (J.map_ideal hDA).symm.trans ((congrArg (Ideal.map f.hom) ha).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hG : g b ∈ J.ideal D :=
    (J.map_ideal hDB) ▸ (Ideal.mem_map_of_mem g.hom hbJ)
  have hNZ : g b ≠ 0 := by
    intro h
    apply hb
    apply AlgebraicGeometry.map_injective_of_isIntegral Y (homOfLE hDB)
    exact h.trans (map_zero g.hom).symm
  have haNZ : a ≠ 0 := by
    intro h0
    have hf0 : f (0 : Γ(Y,A.val)) = 0 := map_zero f.hom
    have hSpan : J.ideal D = ⊥ := by
      rw [hF,h0,hf0]
      exact Ideal.span_singleton_zero
    exact hNZ (Ideal.mem_bot.mp (hSpan ▸ hG))
  exact ⟨A,hA,a,isRegular_iff_ne_zero.mpr haNZ,ha⟩

theorem actual_integral_principal_atlas_regular_from_test_pullback
    {X Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y) (x : X)
    (J : Y.IdealSheafData) (hJ : PrincipalAffineAroundEveryPoint J)
    (hR : RegularPrincipalAroundEveryPoint (J.comap f)) :
    RegularPrincipalAroundEveryPoint J := by
  obtain ⟨A,hA,a,ha⟩ := hJ (f x)
  have hx : x ∈ f ⁻¹ᵁ A.val := (Scheme.Hom.mem_preimage f).mpr hA
  obtain ⟨B,hBa,hB,hBA⟩ := exists_isAffineOpen_mem_and_subset hx
  let C : X.affineOpens := ⟨B,hBa⟩
  let g := f.appLE A.val C.val hBA
  have hG : (J.comap f).ideal C = Ideal.span (Set.singleton (g a)) :=
    actual_principal_ideal_comap_on_smaller_affine f J A C hBA a ha
  have hReg : IsRegular (g a) :=
    affine_generator_regular_of_regular_principal_atlas (J.comap f) hR C (g a) hG
  let _ : Nonempty C.val := ⟨⟨x,hB⟩⟩
  let _ : Nontrivial Γ(X,C.val) := Scheme.component_nontrivial X C.val
  have haNZ : a ≠ 0 := fun hz => hReg.ne_zero ((congrArg (fun z : Γ(Y,A.val) => g z) hz).trans (map_zero g.hom))
  exact actual_integral_principal_atlas_regular_from_nonzero J hJ A ⟨f x,hA⟩ a haNZ
    (ha.symm ▸ Ideal.subset_span (Set.mem_singleton a))

end EPI.ActualIntegralPrincipalAtlasRegular
