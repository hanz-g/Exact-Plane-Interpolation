/-
The basis-to-isomorphism argument is adapted from pinned Tau Ceti
AlgebraicGeometry.Modules.Sheaf (Apache-2.0). The proof only uses the
already-built Mathlib sheaf and scheme APIs.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Sheaves.SheafCondition.Sites

namespace BiranII.SchemeModuleAffineCover
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option autoImplicit false
universe u v

/-- It suffices to check an actual module map on affine opens subordinate to
an actual covering family of opens. No extra claims about the open schemes
or the coefficients are included. -/
theorem isIso_of_affine_refinements
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type v} (C : ι → X.Opens) (hC : (⨆ i, C i) = ⊤)
    (H : ∀ (i : ι) (V : X.affineOpens), V.val ≤ C i → IsIso (φ.app V.val)) :
    IsIso φ := by
  let B : (Σ i : ι, {V : X.affineOpens // V.val ≤ C i}) → X.Opens :=
    fun z => z.2.val.val
  have hB : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U x hx
    have htop : x ∈ (⨆ i, C i) := hC.symm ▸ Opens.mem_top x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    have hxi : x ∈ U ⊓ C i := ⟨hx, hi⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxi (U ⊓ C i).isOpen
    change V ≤ U ⊓ C i at hVU
    have hVi : V ≤ C i := hVU.trans inf_le_right
    exact ⟨V, ⟨⟨i, ⟨⟨V, hV⟩, hVi⟩⟩, rfl⟩, hxV, hVU.trans inf_le_left⟩
  let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) ⟶
      ⟨N.presheaf, N.isSheaf⟩ := ObjectProperty.homMk φ.mapPresheaf
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB
    (fun z => H z.1 z.2.val z.2.property)
  have : IsIso ((TopCat.Sheaf.forget _ _).map ψ) := Functor.map_isIso _ _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U =>
    NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget _ _).map ψ) (op U)

end BiranII.SchemeModuleAffineCover
