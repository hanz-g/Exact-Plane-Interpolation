import BiranIINativeExceptionalRegularPrincipalAtlas

namespace BiranII.RegularPrincipalIdealOpenCover
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open BiranII.NativeExceptionalRegularPrincipalAtlas
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem top_ideal_has_regular_principal_atlas (X : Scheme.{u}) :
    RegularPrincipalAroundEveryPoint (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V,hVa,hV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let V₀ : X.affineOpens := ⟨V,hVa⟩
  refine ⟨V₀,hV,1,isRegular_one,?_⟩
  change (⊤ : Ideal Γ(X,V)) = Ideal.span ({1} : Set Γ(X,V))
  exact Ideal.span_singleton_one.symm

theorem regular_principal_ideal_of_actual_open_cover
    {X : Scheme.{u}} (C : X.OpenCover) (D : X.IdealSheafData)
    (hD : ∀ a, RegularPrincipalAroundEveryPoint (D.comap (C.f a))) :
    RegularPrincipalAroundEveryPoint D := by
  intro x
  let i := C.idx x
  obtain ⟨z,hz⟩ := C.covers x
  let _ : IsOpenImmersion (C.f i) := C.map_prop i
  obtain ⟨V,hV,c,hc,hcD⟩ := hD i z
  exact hz ▸ regular_principal_around_image_of_open_immersion (C.f i) D V z hV c hc hcD

theorem regular_principal_ideal_of_flat_pullback
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (D : Y.IdealSheafData)
    (hD : RegularPrincipalAroundEveryPoint D) :
    RegularPrincipalAroundEveryPoint (D.comap f) := by
  intro x
  obtain ⟨U,hU,c,hc,hcD⟩ := hD (f x)
  have hx : x ∈ f ⁻¹ᵁ U.val := (Scheme.Hom.mem_preimage f).mpr hU
  obtain ⟨V,hVa,hV,hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  let V₀ : X.affineOpens := ⟨V,hVa⟩
  let q := f.appLE U.val V₀.val hVU
  let _ := q.hom.toAlgebra
  have : Module.Flat Γ(Y,U.val) Γ(X,V₀.val) := f.flat_appLE U.property V₀.property hVU
  let b := q c
  have hc' : IsSMulRegular Γ(Y,U.val) c := hc.left
  have hb : IsSMulRegular Γ(X,V₀.val) b := by
    simpa only [RingHom.algebraMap_toAlgebra] using hc'.of_flat (S := Γ(X,V₀.val))
  refine ⟨V₀,hV,b,(Commute.isRegular_iff (fun r => mul_comm b r)).mpr hb,?_⟩
  exact actual_principal_ideal_comap_on_smaller_affine f D U V₀ hVU c hcD

end
end BiranII.RegularPrincipalIdealOpenCover
