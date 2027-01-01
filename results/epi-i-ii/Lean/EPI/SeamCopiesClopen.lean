import EPI.SeamCopiesSections

/-! The sections of the glued family are a disjoint clopen partition, including at non-closed points. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {J : Type u} {p : J → Patch n Z}
variable (h : Covers p)

theorem copy_iso (i : Fin n) : copy h i ≫ (iso h).hom = sectionOf Z i := by
  rw [copy,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem copy_index (i j : Fin n) (x y : Z) (k : copy h i x = copy h j y) : i = j := by
  apply index_unique i j x y
  rw [← copy_iso h,← copy_iso h j,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,k]

theorem copy_cover (z : glued h) : ∃ i : Fin n, ∃ x : Z, copy h i x = z := by
  obtain ⟨i,x,b⟩ := cover ((iso h).hom z)
  refine ⟨i,x,(iso h).hom.homeomorph.injective ?_⟩
  change (iso h).hom (copy h i x) = _
  rw [← Scheme.Hom.comp_apply,copy_iso,b]
  rfl

theorem copy_unique (z : glued h) : ∃! i, z ∈ Set.range (copy h i) := by
  obtain ⟨i,x,rfl⟩ := copy_cover h z
  exact ⟨i,⟨x,rfl⟩,fun j ⟨y,m⟩ => copy_index h j i _ _ m⟩

theorem copy_compl (i : Fin n) :
    (Set.range (copy h i))ᶜ = ⋃ j : Fin n, ⋃ (_ : j ≠ i), Set.range (copy h j) := by
  ext z
  rw [Set.mem_iUnion₂]
  constructor
  · intro m
    obtain ⟨j,x,rfl⟩ := copy_cover h z
    exact ⟨j,fun e => m ⟨x,by rw [e]⟩,x,rfl⟩
  · rintro ⟨j,q,x,rfl⟩ ⟨y,m⟩
    exact q (copy_index h _ _ _ _ m.symm)

theorem clopen (i : Fin n) : IsClopen (Set.range (copy h i)) := by
  refine ⟨isOpen_compl_iff.mp ?_,IsOpenImmersion.isOpen_range _⟩
  rw [copy_compl]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => IsOpenImmersion.isOpen_range _

end
end EPI.Incidence.Coble.Copies
