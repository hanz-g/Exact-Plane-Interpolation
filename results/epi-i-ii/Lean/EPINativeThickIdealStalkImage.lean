import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.RingTheory.Ideal.Maps

/-! The actual included ideal-times-module subobject, on the same
native stalk. The principal equation of the ambient ideal determines
the entire image of its actual tensor-multiplication arrow, without
an assumed image or a local splitting of the modified sheaf. -/
namespace EPI.NativeThickIdealStalkImage
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

/-- The map of the actual ideal sheaf into its local ring, using the
canonical unit-module stalk equivalence. -/
def includedIdealStalk {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    I.sheaf.presheaf.stalk x →ₗ[X.presheaf.stalk x] X.presheaf.stalk x := by
  letI := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  exact (unitStalkLinearEquiv x).symm.toLinearMap.comp (I.sheafι.stalkₗ x)

theorem actual_native_included_ideal_stalk_germ
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) (x : X) (hx : x ∈ U)
    (s : Γ(I.sheaf, U)) :
    includedIdealStalk I x (I.sheaf.presheaf.germ U x hx s) =
      X.presheaf.germ U x hx (I.sheafι.app U s) := by
  let _ := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  let e := unitStalkLinearEquiv x
  let c : Γ(X, U) := I.sheafι.app U s
  have h := Hom.stalkₗ_germ I.sheafι U x hx s
  calc
    includedIdealStalk I x (I.sheaf.presheaf.germ U x hx s) =
        e.symm (I.sheafι.stalkₗ x (I.sheaf.presheaf.germ U x hx s)) := rfl
    _ = e.symm
        ((presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).germ U x hx c) :=
      congrArg (fun z ↦ e.symm z) h
    _ = X.presheaf.germ U x hx c := unitStalkLinearEquiv_symm_germ x U hx c

/-- The literal image of the actual included ideal sheaf in the
local ring is the stalk ideal, not just an abstract isomorphic ideal. -/
theorem actual_native_included_ideal_stalk_range
    {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    (LinearMap.range (includedIdealStalk I x) : Ideal (X.presheaf.stalk x)) =
      I.stalkIdeal x := by
  let A : Ideal (X.presheaf.stalk x) := LinearMap.range (includedIdealStalk I x)
  apply le_antisymm
  · intro t ht
    obtain ⟨s, rfl⟩ := (show t ∈ LinearMap.range (includedIdealStalk I x) from ht)
    obtain ⟨U, hxU, a, rfl⟩ := I.sheaf.presheaf.exists_germ_eq s
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := U) hxU
    rw [← I.sheaf.presheaf.germ_res_apply (homOfLE hVU) x hxV]
    rw [actual_native_included_ideal_stalk_germ]
    have hm : I.sheafι.app V (I.sheaf.presheaf.map (homOfLE hVU).op a) ∈
        I.ideal ⟨V, hV⟩ := by
      rw [← I.sections_eq_ideal ⟨V, hV⟩]
      exact I.sheafι_app_mem V _
    rw [I.stalkIdeal_eq_map ⟨V, hV⟩ x hxV]
    exact Ideal.mem_map_of_mem (X.presheaf.germ V x hxV).hom hm
  · obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    change I.stalkIdeal x ≤ A
    rw [I.stalkIdeal_eq_map ⟨U, hU⟩ x hxU]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have hs : a ∈ I.sections U := (I.sections_eq_ideal ⟨U, hU⟩).symm ▸ ha
    change (X.presheaf.germ U x hxU).hom a ∈ LinearMap.range (includedIdealStalk I x)
    refine ⟨I.sheaf.presheaf.germ U x hxU (I.sectionMk a hs), ?_⟩
    rw [actual_native_included_ideal_stalk_germ, I.sheafι_app_sectionMk]

/-- The actual tensor multiplication by the included ambient ideal. -/
abbrev idealMultiply {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :
    I.sheaf ⊗ M ⟶ M :=
  I.sheafι ▷ M ≫ (λ_ M).hom

/-- On pure stalk tensors the actual multiplication arrow reads
the original included ideal scalar times the original module value. -/
theorem actual_native_ideal_multiply_stalk_tmul
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (x : X)
    (s : I.sheaf.presheaf.stalk x) (t : M.presheaf.stalk x) :
    (idealMultiply I M).stalkₗ x
      ((TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf I.sheaf M x).symm
        (s ⊗ₜ[X.presheaf.stalk x] t)) = includedIdealStalk I x s • t := by
  let e := TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf I.sheaf M x
  obtain ⟨U, hxU, a, rfl⟩ := I.sheaf.presheaf.exists_germ_eq s
  obtain ⟨V, hVU, hxV, b, rfl⟩ := M.presheaf.exists_le_germ_eq t hxU
  rw [← I.sheaf.presheaf.germ_res_apply (homOfLE hVU) x hxV]
  let a' := I.sheaf.presheaf.map (homOfLE hVU).op a
  have he : e.symm
      (I.sheaf.presheaf.germ V x hxV a' ⊗ₜ[X.presheaf.stalk x]
        M.presheaf.germ V x hxV b) =
      (I.sheaf ⊗ M).presheaf.germ V x hxV (tmulRight I.sheaf b a') :=
    e.symm_apply_eq.mpr (tensorStalkEquiv_germ_tmulRight I.sheaf a' b hxV).symm
  change (idealMultiply I M).stalkₗ x (e.symm
      (I.sheaf.presheaf.germ V x hxV a' ⊗ₜ[X.presheaf.stalk x]
        M.presheaf.germ V x hxV b)) = _
  rw [he, Hom.stalkₗ_germ]
  let c : Γ(X, V) := I.sheafι.app V a'
  have hm : (idealMultiply I M).app V (tmulRight I.sheaf b a') =
      c • b := by
    change (λ_ M).hom.app V ((I.sheafι ▷ M).app V (tmulRight I.sheaf b a')) = _
    exact (congrArg (fun w ↦ (λ_ M).hom.app V w)
      (whiskerRight_app_tmulRight I.sheaf I.sheafι b a')).trans
        (leftUnitor_hom_app_tmulRight c b)
  rw [hm, M.germ_smul, actual_native_included_ideal_stalk_germ]

/-- The actual image of the tensor multiplication by an ideal
principal at this stalk is precisely the multiples of its literal
generator in that same module stalk. -/
theorem actual_native_principal_ideal_multiply_stalk_image
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (x : X)
    (g : X.presheaf.stalk x) (hg : I.stalkIdeal x = Ideal.span {g})
    (w : M.presheaf.stalk x) :
    w ∈ LinearMap.range ((idealMultiply I M).stalkₗ x) ↔
      ∃ v : M.presheaf.stalk x, g • v = w := by
  let R := X.presheaf.stalk x
  let e := TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf I.sheaf M x
  let m := (idealMultiply I M).stalkₗ x
  let μ : (I.sheaf.presheaf.stalk x ⊗[R] M.presheaf.stalk x) →ₗ[R]
      M.presheaf.stalk x := m.comp e.symm.toLinearMap
  have hIncl : (LinearMap.range (includedIdealStalk I x) : Ideal R) = Ideal.span {g} :=
    (actual_native_included_ideal_stalk_range I x).trans hg
  have hPure (s : I.sheaf.presheaf.stalk x) (t : M.presheaf.stalk x) :
      μ (s ⊗ₜ[R] t) = includedIdealStalk I x s • t :=
    actual_native_ideal_multiply_stalk_tmul I M x s t
  constructor
  · rintro ⟨u, rfl⟩
    have hc : ∀ a : I.sheaf.presheaf.stalk x ⊗[R] M.presheaf.stalk x,
        ∃ v : M.presheaf.stalk x, g • v = μ a := by
      intro a
      induction a using TensorProduct.inductionOn with
      | tmul s t =>
        have hs : includedIdealStalk I x s ∈ Ideal.span {g} := by
          rw [← hIncl]
          exact LinearMap.mem_range_self (includedIdealStalk I x) s
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hs
        refine ⟨r • t, ?_⟩
        rw [hPure, ← mul_smul, ← hr]
      | add a b ha hb =>
        obtain ⟨v, hv⟩ := ha
        obtain ⟨w, hw⟩ := hb
        exact ⟨v+w, by rw [smul_add, hv, hw, map_add]⟩
    obtain ⟨v, hv⟩ := hc (e u)
    refine ⟨v, hv.trans ?_⟩
    change m (e.symm (e u)) = m u
    exact congrArg (fun z ↦ m z) (e.symm_apply_apply u)
  · rintro ⟨v, rfl⟩
    have hgmem : g ∈ LinearMap.range (includedIdealStalk I x) := by
      change g ∈ (LinearMap.range (includedIdealStalk I x) : Ideal R)
      rw [hIncl]
      exact Ideal.subset_span (Set.mem_singleton g)
    obtain ⟨s, hs⟩ := hgmem
    refine ⟨e.symm (s ⊗ₜ[R] v), ?_⟩
    exact (hPure s v).trans (congrArg (· • v) hs)

end
end EPI.NativeThickIdealStalkImage
