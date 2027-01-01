import Mathlib.AlgebraicGeometry.AffineScheme

/-! The actual open swept out by good affine neighbourhoods is
cofinally covered by them if their property restricts to smaller
actual affines. No schematic union is replaced by this open. -/
noncomputable section
namespace EPI.ActualGoodAffineOpenLocus
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {Y : Scheme.{u}}

def goodAffineOpenLocus (P : Y.affineOpens → Prop) : Y.Opens :=
  ⨆ V : {V : Y.affineOpens // P V}, V.val.val

theorem mem_goodAffineOpenLocus_iff (P : Y.affineOpens → Prop) (x : Y) :
    x ∈ goodAffineOpenLocus P ↔ ∃ V : Y.affineOpens, x ∈ V.val ∧ P V := by
  change x ∈ ⨆ V : {V : Y.affineOpens // P V}, V.val.val ↔ _
  constructor
  · intro hx
    obtain ⟨V,hV⟩ := Opens.mem_iSup.mp hx
    exact ⟨V.val,hV,V.property⟩
  · rintro ⟨V,hx,hV⟩
    exact Opens.mem_iSup.mpr ⟨⟨V,hV⟩,hx⟩

theorem goodAffineOpenLocus_cofinal (P : Y.affineOpens → Prop)
    (hP : ∀ {A B : Y.affineOpens}, B.val ≤ A.val → P A → P B)
    (U : Y.Opens) (hU : U ≤ goodAffineOpenLocus P) (x : U) :
    ∃ V : Y.affineOpens, V.val ≤ U ∧ x.val ∈ V.val ∧ P V := by
  obtain ⟨W,hxW,hW⟩ := (mem_goodAffineOpenLocus_iff P x.val).mp (hU x.property)
  have hx : x.val ∈ U ⊓ W.val := Opens.mem_inf.mpr ⟨x.property,hxW⟩
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx (U ⊓ W.val).isOpen
  exact ⟨⟨V,hV⟩,hVU.trans inf_le_left,hxV,hP (hVU.trans inf_le_right) hW⟩

theorem goodAffineOpenLocus_contains_morphism_range
    {Z : Scheme.{u}} (j : Z ⟶ Y) (P : Y.affineOpens → Prop)
    (h : ∀ x : Z, ∃ V : Y.affineOpens, j x ∈ V.val ∧ P V) :
    Set.range j ⊆ Set.range (goodAffineOpenLocus P).ι := by
  rintro _ ⟨x,rfl⟩
  let z : goodAffineOpenLocus P := ⟨j x,(mem_goodAffineOpenLocus_iff P (j x)).mpr (h x)⟩
  exact ⟨z,rfl⟩

end EPI.ActualGoodAffineOpenLocus
