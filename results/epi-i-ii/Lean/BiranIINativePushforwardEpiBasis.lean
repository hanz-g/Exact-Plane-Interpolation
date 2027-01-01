import EPINativeSectionNaturality
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The ordinary pushforward of the original module map is epi once local
sections lift on a basis. No derived, affine, or quasicoherent hypotheses
are used in this bridge. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace BiranII.NativePushforwardEpiBasis
universe u v
set_option autoImplicit false

theorem native_epi_of_basis_section_lifts {Y : Scheme.{u}} {M N : Y.Modules}
    (f : M ⟶ N) {ι : Type v} (V : ι → Y.Opens)
    (hV : Opens.IsBasis (Set.range V))
    (hf : ∀ i, Function.Surjective (f.app (V i))) : Epi f := by
  constructor
  intro P g h e
  refine Scheme.Modules.hom_ext g h (fun U => ?_)
  ext s
  classical
  have hb (x : U) : ∃ i, x.val ∈ V i ∧ V i ≤ U := by
    obtain ⟨O, ⟨i,rfl⟩, hx, hiU⟩ := (Opens.isBasis_iff_nbhd.mp hV) x.property
    exact ⟨i,hx,hiU⟩
  choose ii hi hU using hb
  let D : U → Y.Opens := fun x => V (ii x)
  let j (x : U) : D x ⟶ U := homOfLE (hU x)
  have hCov : U ≤ ⨆ x : U, D x := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hi ⟨x,hx⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := ⟨P.presheaf,P.isSheaf⟩
  refine F.eq_of_locally_eq' D U j hCov _ _ (fun x => ?_)
  obtain ⟨t,ht⟩ := hf (ii x) (N.presheaf.map (j x).op s)
  have p := ConcreteCategory.congr_hom
    (congrArg (fun m : M ⟶ P => m.app (D x)) e) t
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ht] at p
  exact (EPI.NativeSectionNaturality.app_restrict g (j x) s).symm.trans (p.trans (EPI.NativeSectionNaturality.app_restrict h (j x) s))

theorem actual_native_pushforward_epi_of_basis_section_lifts
    {X Y : Scheme.{u}} (p : X ⟶ Y) {M N : X.Modules} (f : M ⟶ N)
    {ι : Type v} (V : ι → Y.Opens) (hV : Opens.IsBasis (Set.range V))
    (hf : ∀ i, Function.Surjective (f.app (p ⁻¹ᵁ V i))) :
    Epi ((Scheme.Modules.pushforward p).map f) := by
  refine native_epi_of_basis_section_lifts ((Scheme.Modules.pushforward p).map f) V hV ?_
  intro i
  exact hf i

end BiranII.NativePushforwardEpiBasis
