import EPIPaperICommonFastModelFiniteLine

/-! I, §7.1. Extending functions from the main line across two disjoint attached paths on any open. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. On an affine open lift a root function with a prescribed value on one attached subcurve. -/
variable {U V W : X.Opens} {D R : Scheme.{u}}

/-- Restriction to the inverse image of an open. -/
abbrev part (f : Y ⟶ X) (h : V ≤ U) :=
  Y.presheaf.map (homOfLE (f.preimage_mono h)).op

theorem part_app (f : Y ⟶ X) (h : V ≤ U) (c : Γ(X,U)) :
    part f h (f.app U c) = f.app V (X.presheaf.map (homOfLE h).op c) := by
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) c).symm

theorem part_twice (f : Y ⟶ X) (h : V ≤ U) (k : W ≤ V) (c : Γ(Y,f ⁻¹ᵁ U)) :
    part f k (part f h c) = part f (k.trans h) c := by
  unfold part
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem lift_component (i : Y ⟶ X) [IsClosedImmersion i]
    (j : Z ⟶ X) [IsClosedImmersion j] (c : Γ(X,U)) (s : Γ(Y,i ⁻¹ᵁ U))
    (e : s - i.app U c ∈ (j.ker.comap i).sections (i ⁻¹ᵁ U)) (a : IsAffineOpen V)
    (h : V ≤ U) :
    ∃ t : Γ(X,V), i.app V t = part i h s ∧ j.app V t = part j h (j.app U c) := by
  have k := map_mem_ideal e ⟨_,a.preimage i⟩ (homOfLE (i.preimage_mono h))
  rw [ideal_comap_of_le _ _ ⟨V,a⟩ _ le_rfl,Scheme.Hom.appLE_eq_app,
    Ideal.mem_map_iff_of_surjective _ (i.app_surjective V a)] at k
  obtain ⟨r,b,k⟩ := k
  rw [j.ker_apply,RingHom.mem_ker] at b
  refine ⟨r + X.presheaf.map (homOfLE h).op c,?_,?_⟩
  · change i.app V r = part i h (s - i.app U c) at k
    rw [_root_.map_add,k,_root_.map_sub,part_app,sub_add_cancel]
  change j.app V r = 0 at b
  rw [_root_.map_add,b,zero_add,part_app]
end

section
/-! I, §7.1. Interpolation between disjoint paths by the affine Chinese remainder theorem. -/
variable {U V W : X.Opens} {D R : Scheme.{u}}

theorem split_one (i : Y ⟶ X) [IsClosedImmersion i]
    (j : Z ⟶ X) [IsClosedImmersion j] (d : i.ker ⊔ j.ker = ⊤) (a : IsAffineOpen V) :
    ∃ x y : Γ(X,V), x+y = 1 ∧ i.app V x = 0 ∧ j.app V y = 0 := by
  have z : (1 : Γ(X,V)) ∈ (i.ker ⊔ j.ker).ideal ⟨V,a⟩ := by rw [d];trivial
  change (1 : Γ(X,V)) ∈ i.ker.ideal ⟨V,a⟩ ⊔ j.ker.ideal ⟨V,a⟩ at z
  rw [i.ker_apply,j.ker_apply,Submodule.mem_sup] at z
  obtain ⟨x,hx,y,hy,w⟩ := z
  exact ⟨x,y,w,hx,hy⟩

theorem lift_three (i : Y ⟶ X) [IsClosedImmersion i]
    (j : Z ⟶ X) [IsClosedImmersion j] (k : D ⟶ X) [IsClosedImmersion k]
    (w : j.ker ⊔ k.ker = ⊤) (s : Γ(Y,i ⁻¹ᵁ U)) (c d : Γ(X,U))
    (e : s - i.app U c ∈ (j.ker.comap i).sections (i ⁻¹ᵁ U))
    (g : s - i.app U d ∈ (k.ker.comap i).sections (i ⁻¹ᵁ U))
    (a : IsAffineOpen V) (h : V ≤ U) :
    ∃ t : Γ(X,V), i.app V t = part i h s ∧ j.app V t = part j h (j.app U c) ∧
      k.app V t = part k h (k.app U d) := by
  obtain ⟨x,y,o,b,p⟩ := split_one _ _ w a
  obtain ⟨u,u₁,u₂⟩ := lift_component i j c s e a h
  obtain ⟨v,v₁,v₂⟩ := lift_component i k d s g a h
  have r : j.app V y = 1 := by
    simpa only [_root_.map_add,b,zero_add,map_one] using congrArg (j.app V) o
  have t : k.app V x = 1 := by
    simpa only [_root_.map_add,p,add_zero,map_one] using congrArg (k.app V) o
  refine ⟨x*v+y*u,?_,?_,?_⟩
  · rw [_root_.map_add,_root_.map_mul,_root_.map_mul,v₁,u₁,← add_mul,← _root_.map_add,o,
      map_one,one_mul]
  · rw [_root_.map_add,_root_.map_mul,_root_.map_mul,b,r,zero_mul,one_mul,zero_add,u₂]
  rw [_root_.map_add,_root_.map_mul,_root_.map_mul,p,t,zero_mul,one_mul,add_zero,v₂]
end

section
/-! I, §7.1. Detection on the three pieces commutes with restriction. -/
variable {U V W : X.Opens} {D R : Scheme.{u}}

theorem three_ext (i : Y ⟶ X) [IsClosedImmersion i]
    (j : Z ⟶ X) [IsClosedImmersion j] (k : D ⟶ X) [IsClosedImmersion k]
    (w : i.ker ⊓ (j.ker ⊓ k.ker) = ⊥) {s t : Γ(X,V)}
    (p : i.app V s = i.app V t) (q : j.app V s = j.app V t) (r : k.app V s = k.app V t) :
    s = t := by
  have a : s-t ∈ (i.ker ⊓ (j.ker ⊓ k.ker)).sections V := by
    rw [sections_inf,sections_inf]
    exact ⟨ker_sections i V _ (by rw [_root_.map_sub,p,sub_self]),
      ker_sections j V _ (by rw [_root_.map_sub,q,sub_self]),
      ker_sections k V _ (by rw [_root_.map_sub,r,sub_self])⟩
  rw [w,sections_bot,Ideal.mem_bot] at a
  exact sub_eq_zero.mp a

theorem smaller (f : Y ⟶ X) {s : Γ(Y,f ⁻¹ᵁ U)}
    (h : V ≤ U) (k : W ≤ V) {t : Γ(X,V)} (e : f.app V t = part f h s) :
    f.app W (X.presheaf.map (homOfLE k).op t) = part f (k.trans h) s := by
  rw [← part_app,e,part_twice]

theorem glue_app (f : Y ⟶ X) {s : Γ(Y,f ⁻¹ᵁ U)} {ι : Type u}
    (O : ι → X.Opens) (h : ∀ i, O i ≤ U) (a : U ≤ ⨆ i, O i)
    {v : ∀ i, Γ(X,O i)} {t : Γ(X,U)}
    (w : ∀ i, f.app (O i) (v i) = part f (h i) s)
    (b : ∀ i, X.presheaf.map (homOfLE (h i)).op t = v i) : f.app U t = s := by
  refine Y.sheaf.eq_of_locally_eq' (fun i => f ⁻¹ᵁ O i) (f ⁻¹ᵁ U)
    (fun i => homOfLE (f.preimage_mono (h i))) ?_ _ _ ?_
  · rw [← f.preimage_iSup]
    exact f.preimage_mono a
  intro i
  change part f (h i) (f.app U t) = part f (h i) s
  rw [part_app,b,w]
end

section
/-! I, §7.1. A function on the main component matching the given functions on both paths extends to the entire union. -/
variable {U V W : X.Opens} {D R : Scheme.{u}}

theorem glue_three (i : Y ⟶ X) [IsClosedImmersion i]
    (j : Z ⟶ X) [IsClosedImmersion j] (k : D ⟶ X) [IsClosedImmersion k]
    (p : i.ker ⊓ (j.ker ⊓ k.ker) = ⊥)
    (w : j.ker ⊔ k.ker = ⊤) (s : Γ(Y,i ⁻¹ᵁ U)) (c d : Γ(X,U))
    (e : s - i.app U c ∈ (j.ker.comap i).sections (i ⁻¹ᵁ U))
    (g : s - i.app U d ∈ (k.ker.comap i).sections (i ⁻¹ᵁ U)) :
    ∃ t : Γ(X,U), i.app U t = s ∧ j.app U t = j.app U c ∧ k.app U t = k.app U d := by
  choose O a x h using fun x : U => exists_isAffineOpen_mem_and_subset x.property
  have l : U ≤ ⨆ x, O x := by
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,hy⟩,x _⟩
  choose v m n z using fun u => lift_three i j k w s c d e g (a u) (h u)
  have r : TopCat.Presheaf.IsCompatible X.presheaf O v := by
    intro u t
    apply three_ext i j k p
    · exact (smaller i (h u) inf_le_left (m u)).trans (smaller i (h t) inf_le_right (m t)).symm
    · exact (smaller j (h u) inf_le_left (n u)).trans (smaller j (h t) inf_le_right (n t)).symm
    exact (smaller k (h u) inf_le_left (z u)).trans (smaller k (h t) inf_le_right (z t)).symm
  obtain ⟨t,b,_⟩ := X.sheaf.existsUnique_gluing' O U (fun u => homOfLE (h u)) l v r
  exact ⟨t,glue_app i O h l m b,glue_app j O h l n b,glue_app k O h l z b⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
