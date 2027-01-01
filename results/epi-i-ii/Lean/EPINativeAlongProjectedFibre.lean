import EPINativeProjectedClosedJet
import EPIExtensionRow
/-! Literal global section fiber product on the actual pulled-back extension
row, not an abstract split model. The right coordinate is the unique
D-ideal-tensored lift of the actual projected spatial jet. -/
namespace EPI.NativeAlongProjectedFibre
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules (sections_injective)
open scoped AlgebraicGeometry
universe u

theorem actual_native_along_projected_fibre
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {A Q : X.Modules} (pole : EPI.ExtRow A Q) (M : InvertibleSheaf X)
    (b : M.obj ⟶ Q) (D : X.IdealSheafData) :
    let R := pole.along b
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    let f : R.E ⟶ pole.E := Limits.pullback.fst pole.p b
    let jet (x : Γ(R.E,⊤)) :=
      ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
        (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x)
    (∀ x : Γ(R.E,⊤), jet x = 0 ↔
      ∃! y : Γ(M.obj ⊗ D.sheaf,⊤), i.app ⊤ y = R.p.app ⊤ x) ∧
    (∀ (l : Γ(pole.E,⊤)) (y : Γ(M.obj ⊗ D.sheaf,⊤)),
      pole.p.app ⊤ l = b.app ⊤ (i.app ⊤ y) ↔
      ∃! x : Γ(R.E,⊤), jet x = 0 ∧ f.app ⊤ x = l ∧ R.p.app ⊤ x = i.app ⊤ y) := by
  let R := pole.along b
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let f : R.E ⟶ pole.E := Limits.pullback.fst pole.p b
  let jet (x : Γ(R.E,⊤)) : Γ((Scheme.Modules.pullback D.subschemeι).obj M.obj,⊤) :=
    ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
      (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x)
  have hd := EPI.NativeProjectedClosedJet.actual_native_projected_closed_jet
    k A R.E M D R.i R.p R.w R.short
  have hProject (x : Γ(R.E,⊤)) : jet x = 0 ↔
      ∃! y : Γ(M.obj ⊗ D.sheaf,⊤), i.app ⊤ y = R.p.app ⊤ x :=
    hd.1 x
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  let B : M.obj ⊗ D.sheaf ⟶ M.obj ⊗ (𝟙_ X.Modules) := M.obj ◁ D.sheafι
  let : Mono B := (D.shortExact_tensor_toPushforwardSubscheme E.obj).mono_f
  let : Mono i := inferInstanceAs (Mono (B ≫ (ρ_ M.obj).hom))
  have hI : Function.Injective (i.app ⊤) := sections_injective i
  have read {U W : X.Modules} (s : Γ(U,⊤)) (g : U ⟶ W) :
      W.unitHomEquivTop (U.unitHomEquivTop.symm s ≫ g) = g.app ⊤ s :=
    (unitHomEquivTop_comp U (U.unitHomEquivTop.symm s) g).trans
      (congrArg (fun z : Γ(U,⊤) => g.app ⊤ z) (U.unitHomEquivTop.apply_symm_apply s))
  have hComp : f ≫ pole.p = R.p ≫ b := Limits.pullback.condition
  refine ⟨hProject,?_⟩
  intro l y
  constructor
  · intro h
    let u := pole.E.unitHomEquivTop.symm l
    let v := M.obj.unitHomEquivTop.symm (i.app ⊤ y)
    have he : u ≫ pole.p = v ≫ b := Q.unitHomEquivTop.injective
      ((read l pole.p).trans (h.trans (read (i.app ⊤ y) b).symm))
    let w : (𝟙_ X.Modules) ⟶ R.E := Limits.pullback.lift u v he
    let x : Γ(R.E,⊤) := R.E.unitHomEquivTop w
    have hw : R.E.unitHomEquivTop.symm x = w := R.E.unitHomEquivTop.symm_apply_apply w
    have hf : w ≫ f = u := Limits.pullback.lift_fst _ _ _
    have hp : w ≫ R.p = v := Limits.pullback.lift_snd _ _ _
    have hxf : (R.E.unitHomEquivTop.symm x : (𝟙_ X.Modules) ⟶ R.E) ≫ f = u :=
      (congrArg (fun m : (𝟙_ X.Modules) ⟶ R.E => m ≫ f) hw).trans hf
    have hxp : (R.E.unitHomEquivTop.symm x : (𝟙_ X.Modules) ⟶ R.E) ≫ R.p = v :=
      (congrArg (fun m : (𝟙_ X.Modules) ⟶ R.E => m ≫ R.p) hw).trans hp
    have hxl : f.app ⊤ x = l :=
      (read x f).symm.trans ((congrArg
        (fun m : (𝟙_ X.Modules) ⟶ pole.E => pole.E.unitHomEquivTop m) hxf).trans
        (pole.E.unitHomEquivTop.apply_symm_apply l))
    have hxy : R.p.app ⊤ x = i.app ⊤ y :=
      (read x R.p).symm.trans ((congrArg
        (fun m : (𝟙_ X.Modules) ⟶ M.obj => M.obj.unitHomEquivTop m) hxp).trans
        (M.obj.unitHomEquivTop.apply_symm_apply (i.app ⊤ y)))
    have hxj : jet x = 0 :=
      (hProject x).mpr ⟨y,hxy.symm,fun z hz => hI (hz.trans hxy)⟩
    refine ⟨x,⟨hxj,hxl,hxy⟩,?_⟩
    intro x' hx'
    let m' : (𝟙_ X.Modules) ⟶ R.E := R.E.unitHomEquivTop.symm x'
    let m : (𝟙_ X.Modules) ⟶ R.E := R.E.unitHomEquivTop.symm x
    have h₁ : m' ≫ f = m ≫ f := pole.E.unitHomEquivTop.injective
      ((read x' f).trans (hx'.2.1.trans (hxl.symm.trans (read x f).symm)))
    have h₂ : m' ≫ R.p = m ≫ R.p := M.obj.unitHomEquivTop.injective
      ((read x' R.p).trans (hx'.2.2.trans (hxy.symm.trans (read x R.p).symm)))
    have hm : m' = m :=
      Limits.pullback.hom_ext (C := X.Modules) (f := pole.p) (g := b) h₁ h₂
    exact R.E.unitHomEquivTop.symm.injective hm
  · rintro ⟨x,⟨_,hf,hp⟩,_⟩
    have hc := congrArg (fun g : R.E ⟶ Q => g.app ⊤ x) hComp
    rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,hf,hp] at hc
    exact hc

end
end EPI.NativeAlongProjectedFibre
