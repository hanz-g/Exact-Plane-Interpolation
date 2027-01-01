import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Properties

/-! A finite schematic union of reduced actual closed subschemes is reduced.
The zero meet is of actual ideal sheaves, not their set-theoretic supports.
No disjointness, smoothness or line-bundle input is needed. -/
namespace EPI.ActualFiniteSchematicUnionReduced
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_finite_schematic_union_reduced
    {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (J : ι → X.IdealSheafData)
    (hWhole : (⨅ i, J i) = ⊥)
    (hRed : ∀ i, AlgebraicGeometry.IsReduced (J i).subscheme) :
    AlgebraicGeometry.IsReduced X := by
  have hAffine (U : X.affineOpens) : _root_.IsReduced Γ(X,U) := by
    refine ⟨fun s hs => ?_⟩
    have hmem (i : ι) : s ∈ (J i).ideal U := by
      let _ : AlgebraicGeometry.IsReduced (J i).subscheme := hRed i
      rw [← (J i).ker_subschemeι_app U, RingHom.mem_ker]
      exact (hs.map ((J i).subschemeι.app U).hom).eq_zero
    have hInf : (⨅ i, (J i).ideal U) = (⊥ : Ideal Γ(X,U)) := by
      have h := congrArg (fun K : X.IdealSheafData => K.ideal U) hWhole
      simpa only [Scheme.IdealSheafData.ideal_iInf, iInf_apply,
        Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using h
    have hs0 : s ∈ (⊥ : Ideal Γ(X,U)) := hInf ▸ (Ideal.mem_iInf.mpr hmem)
    exact Ideal.mem_bot.mp hs0
  have hLocal (i : X.affineCover.I₀) : AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    let f := X.affineCover.f i
    let _ : IsOpenImmersion f := by dsimp only [f]; infer_instance
    let U : X.affineOpens := ⟨f.opensRange,isAffineOpen_opensRange f⟩
    let _ : _root_.IsReduced Γ(X,U) := hAffine U
    let e := IsOpenImmersion.ΓIsoTop f
    let _ : _root_.IsReduced Γ(X.affineCover.X i,⊤) :=
      isReduced_of_injective e.hom.hom e.commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isAffine_isReduced (X.affineCover.X i)
  exact @AlgebraicGeometry.IsReduced.of_openCover X X.affineCover hLocal

theorem actual_native_finite_schematic_union_with_old_reduced
    {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (hI : AlgebraicGeometry.IsReduced I.subscheme)
    (hJ : ∀ i, AlgebraicGeometry.IsReduced (J i).subscheme) :
    AlgebraicGeometry.IsReduced X := by
  let K : Option ι → X.IdealSheafData := fun o => o.elim I J
  have hK : (⨅ o, K o) = ⊥ := (iInf_option_elim I J).trans hWhole
  apply actual_native_finite_schematic_union_reduced K hK
  intro o
  cases o with
  | none => exact hI
  | some i => exact hJ i

end
end EPI.ActualFiniteSchematicUnionReduced
