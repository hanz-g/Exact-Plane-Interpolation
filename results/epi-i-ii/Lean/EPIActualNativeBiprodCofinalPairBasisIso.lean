import EPIActualNativeModuleCommonImage
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Exact native rank-two criterion: two maps from a genuine line give
an isomorphism from its binary biproduct when, on a cofinal system of
actual opens, the two images of the same local line basis are a basis.
Reuse the actual module sheaf local-image descent; unlike the rank-one
framed-isomorphism descent this applies to an actual rank-two target. -/
noncomputable section
namespace EPI.ActualNativeBiprodCofinalPairBasisIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualModulePointwiseLift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {L M : X.Modules}
variable (f g : L⟶M)
private abbrev m := biprod.desc f g
private abbrev i₀ : L⟶(L⊞L) := biprod.inl
private abbrev i₁ : L⟶(L⊞L) := biprod.inr
private abbrev p₀ : (L⊞L)⟶L := biprod.fst
private abbrev p₁ : (L⊞L)⟶L := biprod.snd

private theorem pair_section_decomposition (U : X.Opens) (s : Γ(L⊞L,U)) :
    (i₀ (L:=L)).app U ((p₀ (L:=L)).app U s)+
      (i₁ (L:=L)).app U ((p₁ (L:=L)).app U s)=s := by
  have H : (p₀ (L:=L))≫(i₀ (L:=L))+(p₁ (L:=L))≫(i₁ (L:=L))=𝟙 (L⊞L) :=
    biprod.total
  have h := congrArg (fun k : (L⊞L)⟶(L⊞L) => k.app U s) H
  simpa only [Hom.add_app,Hom.comp_app,Hom.id_app,AddCommGrpCat.hom_add_apply,
    ConcreteCategory.comp_apply,ConcreteCategory.id_apply] using h

private theorem desc_section (U : X.Opens) (a b : Γ(L,U)) :
    (m f g).app U ((i₀ (L:=L)).app U a+(i₁ (L:=L)).app U b)=
      f.app U a+g.app U b := by
  have h₀ : (m f g).app U ((i₀ (L:=L)).app U a)=f.app U a :=
    congrArg (fun k : L⟶M => k.app U a) (biprod.inl_desc f g)
  have h₁ : (m f g).app U ((i₁ (L:=L)).app U b)=g.app U b :=
    congrArg (fun k : L⟶M => k.app U b) (biprod.inr_desc f g)
  exact (map_add ((m f g).app U).hom _ _).trans (congrArg₂ (·+·) h₀ h₁)

theorem actual_native_biprod_desc_app_bijective_of_pair_basis
    (U : X.Opens) (q : Γ(L,U))
    (hL : Function.Bijective (fun a : Γ(X,U) => a • q))
    (hM : Function.Bijective (fun a : Γ(X,U)×Γ(X,U) =>
      a.1 • f.app U q+a.2 • g.app U q)) :
    Function.Bijective ((m f g).app U) := by
  let b : Γ(X,U)×Γ(X,U) → Γ(L⊞L,U) := fun a =>
    (i₀ (L:=L)).app U (a.1 • q)+(i₁ (L:=L)).app U (a.2 • q)
  have hB (a : Γ(X,U)×Γ(X,U)) :
      (m f g).app U (b a) = a.1 • f.app U q+a.2 • g.app U q :=
    (desc_section f g U (a.1 • q) (a.2 • q)).trans
      (congrArg₂ (·+·) (Hom.app_smul f a.1 q) (Hom.app_smul g a.2 q))
  have hSurj : Function.Surjective b := by
    intro s
    obtain ⟨a,ha⟩ := hL.surjective ((p₀ (L:=L)).app U s)
    obtain ⟨d,hd⟩ := hL.surjective ((p₁ (L:=L)).app U s)
    refine ⟨(a,d),?_⟩
    exact (congrArg₂ (·+·) (congrArg ((i₀ (L:=L)).app U).hom ha)
      (congrArg ((i₁ (L:=L)).app U).hom hd)).trans (pair_section_decomposition U s)
  constructor
  · intro s t h
    obtain ⟨a,rfl⟩ := hSurj s
    obtain ⟨d,rfl⟩ := hSurj t
    exact congrArg b (hM.injective ((hB a).symm.trans (h.trans (hB d))))
  · intro s
    obtain ⟨a,ha⟩ := hM.surjective s
    exact ⟨b a,(hB a).trans ha⟩

theorem actual_native_biprod_desc_isIso_of_cofinal_pair_basis
    (h : ∀ (T : X.Opens) (x : T), ∃ (U : X.Opens) (_ : U⟶T),
      x.val∈U ∧ ∃ q : Γ(L,U),
        Function.Bijective (fun a : Γ(X,U) => a • q) ∧
        Function.Bijective (fun a : Γ(X,U)×Γ(X,U) =>
          a.1 • f.app U q+a.2 • g.app U q)) :
    IsIso (biprod.desc f g) := by
  let m' := biprod.desc f g
  have hloc (T : X.Opens) (x : T) :
      ∃ (U : X.Opens) (_ : U⟶T),x.val∈U ∧ Function.Bijective (m'.app U) := by
    obtain ⟨U,j,hx,q,hL,hM⟩ := h T x
    exact ⟨U,j,hx,actual_native_biprod_desc_app_bijective_of_pair_basis f g U q hL hM⟩
  have hi : ∀ U : X.Opens, Function.Injective (m'.app U) :=
    native_app_injective_of_locally_injective m' (fun U x => by
      obtain ⟨V,j,hx,hB⟩ := hloc U x
      exact ⟨V,j,hx,hB.injective⟩)
  obtain ⟨e,he⟩ : ∃ e : (L⊞L)≅M, e.hom≫𝟙 M=m' :=
    native_iso_of_mutual_local_image m' (𝟙 M) hi (fun U => by
      intro a b hab
      simpa only [Hom.id_app,ConcreteCategory.id_apply] using hab)
      (fun U s x => ⟨U,𝟙 U,x.property,m'.app U s,by
        change m'.app U s=M.presheaf.map (𝟙 U).op (m'.app U s)
        rw [op_id]
        exact (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) (m'.app U s)).symm⟩)
      (fun U s x => by
        obtain ⟨V,j,hx,hB⟩ := hloc U x
        obtain ⟨t,ht⟩ := hB.surjective (M.presheaf.map j.op (Scheme.Modules.Hom.app (X := X) (𝟙 M) U s))
        exact ⟨V,j,hx,t,ht⟩)
  have hm : e.hom=m' := (Category.comp_id e.hom).symm.trans he
  exact (congrArg (fun a : (L⊞L)⟶M => IsIso a) hm).mp (Iso.isIso_hom e)

end EPI.ActualNativeBiprodCofinalPairBasisIso
