import EPINativeSectionNaturality
import EPIActualModulePointwiseLift
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Compare two native modules by their same local images in one
actual ambient module. This packages both injectivity descent and
gluing of local lifts without using an ideal-image or tensor tower. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualModulePointwiseLift
universe u
variable {X : Scheme.{u}} {A B C : X.Modules}

/-- Cofinal actual local injectivity gives injectivity at every open. -/
theorem native_app_injective_of_locally_injective (m : A ⟶ B)
    (hm : ∀ (U : X.Opens) (x : U), ∃ (V : X.Opens) (_ : V ⟶ U),
      x.val ∈ V ∧ Function.Injective (m.app V))
    (U : X.Opens) :
    Function.Injective (m.app U) := by
  classical
  intro s t hst
  choose V j hx hj using hm U
  have hCov : U ≤ ⨆ x : U, V x := fun x hx' =>
    Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨A.presheaf, A.isSheaf⟩
  refine F.eq_of_locally_eq' V U j hCov s t fun x => hj x ?_
  exact (EPI.NativeSectionNaturality.app_restrict m (j x) s).trans
    ((congrArg (B.presheaf.map (j x).op).hom hst).trans
      (EPI.NativeSectionNaturality.app_restrict m (j x) t).symm)

/-- A local lift through one common actual injection is unique, so it
glues on arbitrary opens before assembling the native morphism. -/
theorem exists_native_factor_of_local_values (f : A ⟶ C) (m : B ⟶ C)
    (hm : ∀ U : X.Opens, Function.Injective (m.app U))
    (h : ∀ (U : X.Opens) (s : Γ(A,U)) (x : U), ∃ (V : X.Opens) (j : V ⟶ U),
      x.val ∈ V ∧ ∃ t : Γ(B,V), m.app V t = C.presheaf.map j.op (f.app U s)) :
    ∃ d : A ⟶ B, d ≫ m = f := by
  classical
  refine exists_native_factor_of_every_open f m hm ?_
  intro U s
  choose V j hx t ht using h U s
  have hCov : U ≤ ⨆ x : U, V x := fun x hx' =>
    Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨B.presheaf, B.isSheaf⟩
  obtain ⟨b,hb,_⟩ : ∃! b : Γ(B,U), ∀ x : U, B.presheaf.map (j x).op b = t x :=
    F.existsUnique_gluing' V U j hCov t fun x y => by
      let W := V x ⊓ V y
      let l : W ⟶ V x := homOfLE inf_le_left
      let r : W ⟶ V y := homOfLE inf_le_right
      change B.presheaf.map l.op (t x) = B.presheaf.map r.op (t y)
      apply hm W
      have read (x : U) (k : W ⟶ V x) :
          m.app W (B.presheaf.map k.op (t x)) =
            C.presheaf.map (k ≫ j x).op (f.app U s) :=
        (EPI.NativeSectionNaturality.app_restrict m k (t x)).trans
          ((congrArg (C.presheaf.map k.op).hom (ht x)).trans
            (ConcreteCategory.congr_hom (C.presheaf.map_comp (j x).op k.op) (f.app U s)).symm)
      have hr : l ≫ j x = r ≫ j y := Subsingleton.elim _ _
      exact (read x l).trans
        ((congrArg (fun k : W ⟶ U => C.presheaf.map k.op (f.app U s)) hr).trans (read y r).symm)
  refine ⟨b,?_⟩
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨C.presheaf, C.isSheaf⟩
  refine G.eq_of_locally_eq' V U j hCov _ _ fun x => ?_
  exact (EPI.NativeSectionNaturality.app_restrict m (j x) b).symm.trans
    ((congrArg (m.app (V x)).hom (hb x)).trans (ht x))

private theorem mono_native_of_app_injective (m : A ⟶ B)
    (hm : ∀ U : X.Opens, Function.Injective (m.app U)) : Mono m := by
  constructor
  intro D f g h
  refine Scheme.Modules.hom_ext f g fun U => ?_
  ext s
  exact hm U (congrArg (fun a : D ⟶ B => Scheme.Modules.Hom.app (X := X) a U s) h)

/-- Two actual module inclusions in one actual ambient module have a
common image if each native value locally lifts through the other.
The resulting isomorphism commutes with the original inclusions. -/
theorem native_iso_of_mutual_local_image (f : A ⟶ C) (g : B ⟶ C)
    (hf : ∀ U : X.Opens, Function.Injective (f.app U))
    (hg : ∀ U : X.Opens, Function.Injective (g.app U))
    (hfg : ∀ (U : X.Opens) (s : Γ(A,U)) (x : U), ∃ (V : X.Opens) (j : V ⟶ U),
      x.val ∈ V ∧ ∃ t : Γ(B,V), g.app V t = C.presheaf.map j.op (f.app U s))
    (hgf : ∀ (U : X.Opens) (s : Γ(B,U)) (x : U), ∃ (V : X.Opens) (j : V ⟶ U),
      x.val ∈ V ∧ ∃ t : Γ(A,V), f.app V t = C.presheaf.map j.op (g.app U s)) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  obtain ⟨u,hu⟩ := exists_native_factor_of_local_values f g hg hfg
  obtain ⟨v,hv⟩ := exists_native_factor_of_local_values g f hf hgf
  let _ : Mono f := mono_native_of_app_injective f hf
  let _ : Mono g := mono_native_of_app_injective g hg
  have h₁ : u ≫ v = 𝟙 A := (cancel_mono f).mp (by
    rw [Category.assoc,hv,hu,Category.id_comp])
  have h₂ : v ≫ u = 𝟙 B := (cancel_mono g).mp (by
    rw [Category.assoc,hu,hv,Category.id_comp])
  exact ⟨⟨u,v,h₁,h₂⟩,hu⟩

end EPI.ActualModulePointwiseLift
