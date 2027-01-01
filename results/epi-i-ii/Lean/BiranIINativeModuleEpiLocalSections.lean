import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! The actual local-lift input for a mono-exact row on a framed affine
original Rees arm. This imports neither affine acyclicity nor cohomology. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace BiranII.NativeModuleEpiLocalSections
universe u
set_option autoImplicit false
noncomputable section

theorem actual_native_epi_has_local_section_lift {X : Scheme.{u}} {M N : X.Modules}
    (g : M ⟶ N) [hg : Epi g] (U : X.Opens) (s : Γ(N,U)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (j : V ⟶ U) (t : Γ(M,V)),
      x ∈ V ∧ g.app V t = N.presheaf.map j.op s := by
  let R := X.ringCatSheaf
  let F := SheafOfModules.toSheaf R
  let K := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let _ : PreservesColimitsOfShape WalkingSpan F :=
    (K.preservesColimitsOfShape_iff F WalkingSpan).2
      (preservesColimitsOfShape_of_natIso
        (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm)
  let _ : @Epi (SheafOfModules.{u} R) _ M N g := hg
  let _ : Epi (F.map g) := CategoryTheory.preserves_epi_of_preservesColimit F g
  have hl : Sheaf.IsLocallySurjective (F.map g) :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := F.map g)).mpr inferInstance
  have h : Presheaf.imageSieve (F.map g).hom s ∈ Opens.grothendieckTopology X U :=
    hl.imageSieve_mem s
  obtain ⟨V,j,⟨t,ht⟩,hxV⟩ := h x hx
  exact ⟨V,j,t,hxV,ht⟩

theorem actual_native_epi_has_principal_section_lift {X : Scheme.{u}} {M N : X.Modules}
    (g : M ⟶ N) [Epi g] (U : X.Opens) (hU : IsAffineOpen U)
    (s : Γ(N,U)) (x : X) (hx : x ∈ U) :
    ∃ (d : Γ(X,U)) (t : Γ(M,X.basicOpen d)), x ∈ X.basicOpen d ∧
      g.app (X.basicOpen d) t = N.presheaf.map (homOfLE (X.basicOpen_le d)).op s := by
  obtain ⟨V,j,v,hV,hv⟩ := actual_native_epi_has_local_section_lift g U s x hx
  obtain ⟨d,hd,hxd⟩ := hU.exists_basicOpen_le (⟨x,hV⟩ : V) hx
  let k : X.basicOpen d ⟶ V := homOfLE hd
  let i : X.basicOpen d ⟶ U := homOfLE (X.basicOpen_le d)
  have hk : k ≫ j = i := Subsingleton.elim _ _
  refine ⟨d,M.presheaf.map k.op v,hxd,?_⟩
  have hnat := ConcreteCategory.congr_hom (g.mapPresheaf.naturality k.op) v
  change g.app (X.basicOpen d) (M.presheaf.map k.op v) =
    N.presheaf.map k.op (g.app V v) at hnat
  rw [hnat,hv,← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,hk]

end
end BiranII.NativeModuleEpiLocalSections
