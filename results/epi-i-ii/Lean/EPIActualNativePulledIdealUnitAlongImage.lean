import EPIActualNativeRegularIdealPullback

/-! If the original actual ideal is unit on affine neighbourhoods
of every point of the image, then its actual sheaf-module pullback
is canonically the structure module through the original inclusion.
No global Cartier hypothesis away from the given image is required. -/
noncomputable section
namespace EPI.ActualNativePulledIdealUnitAlongImage
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pulled_ideal_inclusion_isIso_of_unit_affine_at_image
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (h : ∀ x : X, ∃ U : Y.affineOpens, f x ∈ U.val ∧ I.ideal U = ⊤) :
    IsIso (nativePulledIncludedIdeal f I) := by
  have hD : I.comap f = ⊤ := (comap_eq_top_iff I f).mpr (by
    apply top_unique
    intro x _
    obtain ⟨U,hx,hI⟩ := h x
    change f x ∉ I.support
    intro hS
    have hz : f x ∈ Y.zeroLocus (U := U.val) (I.ideal U) :=
      (mem_support_iff_of_mem (I := I) hx).mp hS
    have hOne : (1 : Γ(Y,U.val)) ∈ I.ideal U := by rw [hI]; exact Submodule.mem_top
    have hNo : f x ∉ Y.basicOpen (1 : Γ(Y,U.val)) :=
      (Scheme.mem_zeroLocus_iff Y _ (f x)).mp hz 1 hOne
    exact hNo ((Y.basicOpen_of_isUnit (isUnit_one : IsUnit (1 : Γ(Y,U.val)))).ge hx))
  have hC : ∀ (T : X.Opens) (x : T),
      ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : V.val ≤ T),
        x.val ∈ V.val ∧ V.val ≤ f ⁻¹ᵁ U.val ∧
        ∃ (a : Γ(Y,U.val)) (b : Γ(X,V.val)),
          IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a) ∧
          IsRegular b ∧ b ∈ (I.comap f).ideal V := by
    intro T x
    obtain ⟨U,hx,hI⟩ := h x.val
    let W := T ⊓ (f ⁻¹ᵁ U.val)
    have hxW : x.val ∈ W := Opens.mem_inf.mpr ⟨x.property,(Scheme.Hom.mem_preimage f).mpr hx⟩
    obtain ⟨V,hVa,hV,hVW⟩ := exists_isAffineOpen_mem_and_subset hxW
    refine ⟨U,⟨V,hVa⟩,hVW.trans inf_le_left,hV,hVW.trans inf_le_right,1,1,isRegular_one,?_,isRegular_one,?_⟩
    · exact hI.trans (Ideal.span_singleton_one).symm
    · rw [hD]
      exact Submodule.mem_top
  obtain ⟨e,he⟩ := exists_native_pullback_regular_ideal_iso f I hC
  have hTop : IsIso (I.comap f).sheafι := by
    rw [hD]
    infer_instance
  have hE : IsIso e.hom := inferInstance
  have hComp : IsIso (e.hom ≫ (I.comap f).sheafι) := IsIso.comp_isIso' hE hTop
  exact (congrArg (fun m => IsIso m) he).mp hComp

end EPI.ActualNativePulledIdealUnitAlongImage
