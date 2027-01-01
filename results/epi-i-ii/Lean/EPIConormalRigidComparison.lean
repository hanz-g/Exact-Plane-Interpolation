import EPIConormalExtensionClass

/-! Vanishing of normal sections gives *uniqueness* of the comparison,
not just uniqueness of the equivalence class. -/
namespace EPI
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
namespace ExtRow
variable {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (R S : ExtRow A B)

theorem map_unique (h : Subsingleton (B ⟶ A)) {m n : R.E ⟶ S.E}
    (a : R.i ≫ m = R.i ≫ n) (b : m ≫ S.p = n ≫ S.p) : m = n := by
  obtain ⟨f,hf⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel (m - n)
    (show R.i ≫ (m - n) = 0 by rw [Preadditive.comp_sub,a,sub_self])
  change R.p ≫ f = m - n at hf
  have hf' : f ≫ S.p = 0 := by
    apply (cancel_epi R.p).mp
    rw [← Category.assoc,hf,Preadditive.sub_comp,b,sub_self,comp_zero]
  obtain ⟨t,ht⟩ := KernelFork.IsLimit.lift' S.short.fIsKernel f hf'
  change t ≫ S.i = f at ht
  rw [← ht,h.elim t 0,zero_comp,comp_zero] at hf
  exact sub_eq_zero.mp hf.symm

def Fixed (e : R.E ≅ S.E) : Prop := R.i ≫ e.hom = S.i ∧ e.hom ≫ S.p = R.p

theorem fixed_iff (h : Subsingleton (B ⟶ A)) :
    (∃! e, R.Fixed S e) ↔ R.Same S := by
  refine ⟨fun t => t.exists,?_⟩
  rintro ⟨e,a,b⟩
  exact ⟨e,⟨a,b⟩,fun f g => Iso.ext (map_unique R S h
    (g.1.trans a.symm) (g.2.trans b.symm))⟩
end ExtRow
end

namespace ActualNormalConnecting
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
noncomputable section
universe w
variable {Y : Scheme.{w}}

theorem LineExtension.rigid (L : InvertibleSheaf Y)
    (h : Subsingleton (Cohomology L.obj.dual 0)) :
    Subsingleton (L.obj ⟶ unitLine Y) := by
  let e := cohomologyAddEquivOfIso (LineExtension.unitor L) 0
  have b := ExtRow.read_bijective (B := L.obj) (M := unitLine Y)
    (F := L.tensorRightDualEquivalence) (LineExtension.trivialization L)
  exact ⟨fun a c => b.1 (e.injective (h.elim _ _))⟩

variable {X : Scheme.{w}} {I : X.IdealSheafData}
theorem classify_rigid (h : I.IsEffectiveCartier)
    (z : Subsingleton (Cohomology (normal I) 0)) (R S : conormalRows I) :
    (∃! e, R.Fixed S e) ↔ extensionClass h R = extensionClass h S :=
  (R.fixed_iff S (LineExtension.rigid (conormalBundle h) z)).trans
    ((classify_conormal h).2.1 R S)

theorem unique_lift (h : I.IsEffectiveCartier)
    (z : Subsingleton (Cohomology (normal I) 0)) (R : conormalRows I) :
    (∃! r : conormal I ⟶ R.E, r ≫ R.p = 𝟙 (conormal I)) ↔
      extensionClass h R = 0 := by
  rw [(classify_conormal h).2.2]
  refine ⟨fun t => t.exists,?_⟩
  rintro ⟨r,hr⟩
  refine ⟨r,hr,fun t ht => ?_⟩
  obtain ⟨f,hf⟩ := KernelFork.IsLimit.lift' R.short.fIsKernel (t-r)
    (show (t-r) ≫ R.p = 0 by rw [Preadditive.sub_comp,ht,hr,sub_self])
  change f ≫ R.i = t-r at hf
  have a : Subsingleton (conormal I ⟶ unitLine I.subscheme) :=
    LineExtension.rigid (conormalBundle h) z
  rw [a.elim f 0,zero_comp] at hf
  exact sub_eq_zero.mp hf.symm

end
end ActualNormalConnecting
end EPI
