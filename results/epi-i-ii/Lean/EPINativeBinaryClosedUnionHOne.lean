import BiranIINativeClosedLineDiagram
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-! The actual native binary closed Mayer–Vietoris row for a vector
bundle. The official tensor row's g arrow is the sum of the two literal
closed restrictions after the canonical tensor/pushforward comparison.
An onto joint section sum and vanishing of the two actual component
groups therefore imply vanishing on the actual schematic union. -/
namespace EPI.NativeBinaryClosedUnionHOne
open AlgebraicGeometry CategoryTheory MonoidalCategory
open CategoryTheory.Limits Scheme.IdealSheafData Scheme.Modules
open BiranII.NativeClosedLineDiagram
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem native_binary_tensor_projection_natural
    {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) {I J : X.IdealSheafData} (h : I ≤ J) :
    (tensorLeft E.obj).map (pushforwardSubschemeMap h) ≫ J.tensorPushforwardSubschemeHom E.obj =
      I.tensorPushforwardSubschemeHom E.obj ≫ actualClosedLineRestriction h E.obj := by
  let M := E.obj
  let T := tensorLeft M
  let vI : M ⟶ M ⊗ I.pushforwardSubscheme := (ρ_ M).inv ≫ T.map I.toPushforwardSubscheme
  let vJ : M ⟶ M ⊗ J.pushforwardSubscheme := (ρ_ M).inv ≫ T.map J.toPushforwardSubscheme
  let r := T.map (pushforwardSubschemeMap h)
  let pI := I.tensorPushforwardSubschemeHom M
  let pJ := J.tensorPushforwardSubschemeHom M
  let n := actualClosedLineRestriction h M
  let : Epi (T.map I.toPushforwardSubscheme) := (I.shortExact_tensor_toPushforwardSubscheme M).epi_g
  let : Epi vI := inferInstanceAs (Epi ((ρ_ M).inv ≫ T.map I.toPushforwardSubscheme))
  have hv : vI ≫ r = vJ := by
    dsimp only [vI,vJ,r]
    rw [Category.assoc,← Functor.map_comp,toPushforwardSubscheme_pushforwardSubschemeMap]
  have huI : vI ≫ pI = nativePushPullLineUnit I.subschemeι M := by
    calc
      _ = (ρ_ M).inv ≫ M ◁ I.toPushforwardSubscheme ≫ pI := Category.assoc _ _ _
      _ = _ := I.tensorPushforwardSubschemeHom_unit M
  have huJ : vJ ≫ pJ = nativePushPullLineUnit J.subschemeι M := by
    calc
      _ = (ρ_ M).inv ≫ M ◁ J.toPushforwardSubscheme ≫ pJ := Category.assoc _ _ _
      _ = _ := J.tensorPushforwardSubschemeHom_unit M
  have hn : nativePushPullLineUnit I.subschemeι M ≫ n =
      nativePushPullLineUnit J.subschemeι M := actualClosedLineRestriction_unit h M
  change r ≫ pJ = pI ≫ n
  apply (cancel_epi vI).mp
  rw [← Category.assoc,hv,huJ,← Category.assoc,huI,hn]

theorem actual_native_binary_closed_union_HOne_of_joint_section_sum
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I J : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X)
    (hI : Subsingleton (Cohomology (nativePushPullLine I.subschemeι E.obj) 1))
    (hJ : Subsingleton (Cohomology (nativePushPullLine J.subschemeι E.obj) 1))
    (hSum : Function.Surjective (fun xy :
        Γ(nativePushPullLine I.subschemeι E.obj,⊤) × Γ(nativePushPullLine J.subschemeι E.obj,⊤) =>
      (actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) E.obj).app ⊤ xy.1 +
      (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) E.obj).app ⊤ xy.2)) :
    Subsingleton (Cohomology (nativePushPullLine (I ⊓ J).subschemeι E.obj) 1) := by
  let M := E.obj
  let T := tensorLeft M
  let S₀ := mayerVietoris I J
  let S := S₀.map T
  have hS : S.ShortExact := Scheme.Modules.shortExact_map_tensorLeft M (shortExact_mayerVietoris I J)
  let pI : M ⊗ I.pushforwardSubscheme ⟶ nativePushPullLine I.subschemeι M :=
    I.tensorPushforwardSubschemeHom M
  let pJ : M ⊗ J.pushforwardSubscheme ⟶ nativePushPullLine J.subschemeι M :=
    J.tensorPushforwardSubschemeHom M
  let pS : S.X₃ ⟶ nativePushPullLine (I ⊔ J).subschemeι M :=
    (I ⊔ J).tensorPushforwardSubschemeHom M
  let : IsIso pI := I.isIso_tensorPushforwardSubschemeHom E
  let : IsIso pJ := J.isIso_tensorPushforwardSubschemeHom E
  let : IsIso pS := (I ⊔ J).isIso_tensorPushforwardSubschemeHom E
  let : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  let c : S.X₂ ≅ (M ⊗ I.pushforwardSubscheme) ⊞ (M ⊗ J.pushforwardSubscheme) :=
    T.mapBiprod I.pushforwardSubscheme J.pushforwardSubscheme
  let : Subsingleton (Cohomology (M ⊗ I.pushforwardSubscheme) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr (asIso pI) 1).mpr hI
  let : Subsingleton (Cohomology (M ⊗ J.pushforwardSubscheme) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr (asIso pJ) 1).mpr hJ
  have hMidB : Subsingleton (Cohomology ((M ⊗ I.pushforwardSubscheme) ⊞ (M ⊗ J.pushforwardSubscheme)) 1) :=
    (Scheme.Modules.cohomologyBiprodLinearEquiv k _ _ 1).injective.subsingleton
  have hMid : Subsingleton (Cohomology S.X₂ 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr c 1).mpr hMidB
  let uI₀ : I.pushforwardSubscheme ⟶ S₀.X₂ := biprod.inl
  let uJ₀ : J.pushforwardSubscheme ⟶ S₀.X₂ := biprod.inr
  let g₀ : S₀.X₂ ⟶ S₀.X₃ := S₀.g
  let rI₀ : I.pushforwardSubscheme ⟶ S₀.X₃ :=
    pushforwardSubschemeMap (show I ≤ I ⊔ J from le_sup_left)
  let rJ₀ : J.pushforwardSubscheme ⟶ S₀.X₃ :=
    pushforwardSubschemeMap (show J ≤ I ⊔ J from le_sup_right)
  have hBaseI : uI₀ ≫ g₀ = rI₀ := by
    change (biprod.inl : I.pushforwardSubscheme ⟶ I.pushforwardSubscheme ⊞ J.pushforwardSubscheme) ≫
      biprod.desc (pushforwardSubschemeMap (show I ≤ I ⊔ J from le_sup_left))
        (pushforwardSubschemeMap (show J ≤ I ⊔ J from le_sup_right)) = rI₀
    exact biprod.inl_desc _ _
  have hBaseJ : uJ₀ ≫ g₀ = rJ₀ := by
    change (biprod.inr : J.pushforwardSubscheme ⟶ I.pushforwardSubscheme ⊞ J.pushforwardSubscheme) ≫
      biprod.desc (pushforwardSubschemeMap (show I ≤ I ⊔ J from le_sup_left))
        (pushforwardSubschemeMap (show J ≤ I ⊔ J from le_sup_right)) = rJ₀
    exact biprod.inr_desc _ _
  let uI : M ⊗ I.pushforwardSubscheme ⟶ S.X₂ := T.map uI₀
  let uJ : M ⊗ J.pushforwardSubscheme ⟶ S.X₂ := T.map uJ₀
  let rI : M ⊗ I.pushforwardSubscheme ⟶ S.X₃ := T.map rI₀
  let rJ : M ⊗ J.pushforwardSubscheme ⟶ S.X₃ := T.map rJ₀
  have huI : uI ≫ S.g = rI := (T.map_comp uI₀ g₀).symm.trans
    (congrArg (fun z : I.pushforwardSubscheme ⟶ S₀.X₃ => T.map z) hBaseI)
  have huJ : uJ ≫ S.g = rJ := (T.map_comp uJ₀ g₀).symm.trans
    (congrArg (fun z : J.pushforwardSubscheme ⟶ S₀.X₃ => T.map z) hBaseJ)
  let nI := actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) M
  let nJ := actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M
  have hNatI : rI ≫ pS = pI ≫ nI :=
    native_binary_tensor_projection_natural E (show I ≤ I ⊔ J from le_sup_left)
  have hNatJ : rJ ≫ pS = pJ ≫ nJ :=
    native_binary_tensor_projection_natural E (show J ≤ I ⊔ J from le_sup_right)
  have hpI : Function.Surjective (pI.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (pI.app ⊤)).surjective
  have hpJ : Function.Surjective (pJ.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (pJ.app ⊤)).surjective
  have hpS : Function.Injective (pS.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (pS.app ⊤)).injective
  have hg : Function.Surjective (S.g.app ⊤) := by
    intro z
    obtain ⟨ab,hab⟩ := hSum (pS.app ⊤ z)
    obtain ⟨a,ha⟩ := hpI ab.1
    obtain ⟨b,hb⟩ := hpJ ab.2
    have hEvalI : pS.app ⊤ (S.g.app ⊤ (uI.app ⊤ a)) = nI.app ⊤ ab.1 := by
      have hu := congrArg (fun f : M ⊗ I.pushforwardSubscheme ⟶ S.X₃ => f.app ⊤ a) huI
      have hr : S.g.app ⊤ (uI.app ⊤ a) = rI.app ⊤ a := by
        simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hu
      have hn := congrArg (fun f : M ⊗ I.pushforwardSubscheme ⟶
        nativePushPullLine (I ⊔ J).subschemeι M => f.app ⊤ a) hNatI
      have hn' : pS.app ⊤ (rI.app ⊤ a) = nI.app ⊤ (pI.app ⊤ a) := by
        simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hn
      rw [hr,hn',ha]
    have hEvalJ : pS.app ⊤ (S.g.app ⊤ (uJ.app ⊤ b)) = nJ.app ⊤ ab.2 := by
      have hu := congrArg (fun f : M ⊗ J.pushforwardSubscheme ⟶ S.X₃ => f.app ⊤ b) huJ
      have hr : S.g.app ⊤ (uJ.app ⊤ b) = rJ.app ⊤ b := by
        simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hu
      have hn := congrArg (fun f : M ⊗ J.pushforwardSubscheme ⟶
        nativePushPullLine (I ⊔ J).subschemeι M => f.app ⊤ b) hNatJ
      have hn' : pS.app ⊤ (rJ.app ⊤ b) = nJ.app ⊤ (pJ.app ⊤ b) := by
        simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using hn
      rw [hr,hn',hb]
    refine ⟨uI.app ⊤ a + uJ.app ⊤ b,hpS ?_⟩
    rw [map_add,map_add,hEvalI,hEvalJ]
    exact hab
  have hg0 : Function.Surjective (cohomologyMap S.g 0) := by
    intro z
    obtain ⟨x,hx⟩ := hg (cohomologyZeroEquiv S.X₃ z)
    refine ⟨(cohomologyZeroEquiv S.X₂).symm x,(cohomologyZeroEquiv S.X₃).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap,AddEquiv.apply_symm_apply,hx]
  have hFirst : Subsingleton (Cohomology S.X₁ 1) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y,rfl⟩ := cohomologyδ_surjective hS 0 1 rfl hMid x
    exact (exact_cohomologyMap_cohomologyδ hS 0 1 rfl y).mpr (hg0 y)
  let pK : S.X₁ ⟶ nativePushPullLine (I ⊓ J).subschemeι M :=
    (I ⊓ J).tensorPushforwardSubschemeHom M
  let : IsIso pK := (I ⊓ J).isIso_tensorPushforwardSubschemeHom E
  exact (Scheme.Modules.subsingleton_cohomology_congr (asIso pK) 1).mp hFirst

end
end EPI.NativeBinaryClosedUnionHOne
