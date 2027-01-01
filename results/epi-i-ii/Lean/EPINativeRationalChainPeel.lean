import EPINativeRationalComponentEndpoint
import BiranIINativeClosedLineSourceIso
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! Peeling one actual rational end from a closed schematic union.
The old part need not be the whole ambient scheme. Its H¹ vanishing
is the induction input, whereas the end component and its actual
single-point evaluation are proved from its genus and degree. The
result is the H¹ vanishing of the pulled line on the actual union,
not just a numerical degree implication. -/
namespace EPI.NativeRationalChainPeel
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits
open Scheme.Modules Scheme.IdealSheafData BiranII.NativeClosedLineDiagram
open BiranII.NativeClosedLineSourceIso EPI.NativeRationalComponentEndpoint
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem nativeUnit_top_surj_of_sourceIso
    {X Y Z : Scheme.{u}} (e : Z ≅ Y) (j : Y ⟶ X) (M : X.Modules)
    (h : Function.Surjective ((nativePushPullLineUnit j M).app ⊤)) :
    Function.Surjective ((nativePushPullLineUnit (e.hom ≫ j) M).app ⊤) := by
  let c := nativeClosedLineIsoOfSourceIso e j M
  have hc : Function.Surjective (c.hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).surjective
  have hu : nativePushPullLineUnit j M ≫ c.hom =
      nativePushPullLineUnit (e.hom ≫ j) M :=
    nativeClosedLineIsoOfSourceIso_unit e j M
  rw [← hu]
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp] using hc.comp h

private theorem nativeTriangle_top_surj_of_endpoint
    {X Y Z : Scheme.{u}} (g : Y ⟶ X) (f : Z ⟶ Y) (j : Z ⟶ X)
    (hj : f ≫ g = j) (M : X.Modules)
    (h : Function.Surjective
      ((nativePushPullLineUnit f ((Scheme.Modules.pullback g).obj M)).app ⊤)) :
    Function.Surjective ((nativePushPullLineRestrictionOfTriangle g f j hj M).app ⊤) := by
  subst j
  let A := (Scheme.Modules.pullback g).obj M
  let B := (Scheme.Modules.pullback f).obj A
  let v := (Scheme.Modules.pushforward g).map (nativePushPullLineUnit f A)
  let c := (pushforwardComp f g).hom.app B
  let d := (Scheme.Modules.pushforward (f ≫ g)).map ((pullbackComp f g).hom.app M)
  have hv' : Function.Surjective
      ((nativePushPullLineUnit f A).app (g ⁻¹ᵁ (⊤ : X.Opens))) := by
    rw [g.preimage_top]
    exact h
  have hv : Function.Surjective (v.app ⊤) := hv'
  have hc : Function.Surjective (c.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (c.app ⊤)).surjective
  have hd : Function.Surjective (d.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (d.app ⊤)).surjective
  change Function.Surjective ((v ≫ c ≫ d).app ⊤)
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp] using (hd.comp hc).comp hv

private theorem nativeTensorClosedRestriction_surj
    {X : Scheme.{u}} {I J : X.IdealSheafData} (hIJ : I ≤ J)
    (E : FiniteLocallyFreeSheaf X)
    (h : Function.Surjective ((actualClosedLineRestriction hIJ E.obj).app ⊤)) :
    Function.Surjective
      (((tensorLeft E.obj).map (pushforwardSubschemeMap hIJ)).app ⊤) := by
  let M := E.obj
  let T := tensorLeft M
  let vI : M ⟶ M ⊗ I.pushforwardSubscheme := (ρ_ M).inv ≫ T.map I.toPushforwardSubscheme
  let vJ : M ⟶ M ⊗ J.pushforwardSubscheme := (ρ_ M).inv ≫ T.map J.toPushforwardSubscheme
  let r := T.map (pushforwardSubschemeMap hIJ)
  let pI := I.tensorPushforwardSubschemeHom M
  let pJ := J.tensorPushforwardSubschemeHom M
  let n := actualClosedLineRestriction hIJ M
  let : IsIso pI := I.isIso_tensorPushforwardSubschemeHom E
  let : IsIso pJ := J.isIso_tensorPushforwardSubschemeHom E
  let : Epi (T.map I.toPushforwardSubscheme) := (I.shortExact_tensor_toPushforwardSubscheme M).epi_g
  let : Epi vI := inferInstanceAs (Epi ((ρ_ M).inv ≫ T.map I.toPushforwardSubscheme))
  have hv : vI ≫ r = vJ := by
    dsimp only [vI, vJ, r]
    rw [Category.assoc, ← Functor.map_comp, toPushforwardSubscheme_pushforwardSubschemeMap]
  have huI : vI ≫ pI = nativePushPullLineUnit I.subschemeι M := by
    calc
      _ = (ρ_ M).inv ≫ M ◁ I.toPushforwardSubscheme ≫ pI :=
        Category.assoc _ _ _
      _ = _ := I.tensorPushforwardSubschemeHom_unit M
  have huJ : vJ ≫ pJ = nativePushPullLineUnit J.subschemeι M := by
    calc
      _ = (ρ_ M).inv ≫ M ◁ J.toPushforwardSubscheme ≫ pJ :=
        Category.assoc _ _ _
      _ = _ := J.tensorPushforwardSubschemeHom_unit M
  have hn : nativePushPullLineUnit I.subschemeι M ≫ n =
      nativePushPullLineUnit J.subschemeι M := actualClosedLineRestriction_unit hIJ M
  have hh : r ≫ pJ = pI ≫ n := by
    apply (cancel_epi vI).mp
    rw [← Category.assoc, hv, huJ, ← Category.assoc, huI, hn]
  have hpI : Function.Surjective (pI.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (pI.app ⊤)).surjective
  have hpJ : Function.Injective (pJ.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (pJ.app ⊤)).injective
  intro y
  have hnSurj : Function.Surjective (n.app ⊤) := h
  obtain ⟨x, hx⟩ := hnSurj.comp hpI (pJ.app ⊤ y)
  have hx' := congrArg (fun z : M ⊗ I.pushforwardSubscheme ⟶
      nativePushPullLine J.subschemeι M ↦ z.app ⊤ x) hh
  refine ⟨x, hpJ ?_⟩
  have hEval : pJ.app ⊤ (r.app ⊤ x) = n.app ⊤ (pI.app ⊤ x) := by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using hx'
  exact hEval.trans hx

private theorem nativeUnion_HOne_zero_of_actual_endpoint
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I J : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X)
    (hI : Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj E.obj) 1))
    (hJ : Subsingleton (Cohomology ((Scheme.Modules.pullback J.subschemeι).obj E.obj) 1))
    (h : Function.Surjective
      ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) E.obj).app ⊤)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (I ⊓ J).subschemeι).obj E.obj) 1) := by
  let T := tensorLeft E.obj
  let S := (mayerVietoris I J).map T
  have hS : S.ShortExact := Scheme.Modules.shortExact_map_tensorLeft E.obj (shortExact_mayerVietoris I J)
  let : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  let c : S.X₂ ≅ (E.obj ⊗ I.pushforwardSubscheme) ⊞
      (E.obj ⊗ J.pushforwardSubscheme) :=
    T.mapBiprod I.pushforwardSubscheme J.pushforwardSubscheme
  let : Subsingleton (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 1) :=
    (I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E 1).mpr hI
  let : Subsingleton (Cohomology (E.obj ⊗ J.pushforwardSubscheme) 1) :=
    (J.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E 1).mpr hJ
  have hmidB : Subsingleton
      (Cohomology ((E.obj ⊗ I.pushforwardSubscheme) ⊞ (E.obj ⊗ J.pushforwardSubscheme)) 1) :=
    (Scheme.Modules.cohomologyBiprodLinearEquiv k _ _ 1).injective.subsingleton
  have hmid : Subsingleton (Cohomology S.X₂ 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr c 1).mpr hmidB
  let S₀ := mayerVietoris I J
  let u₀ : J.pushforwardSubscheme ⟶ S₀.X₂ := biprod.inr
  let g₀ : S₀.X₂ ⟶ S₀.X₃ := S₀.g
  let r₀ : J.pushforwardSubscheme ⟶ S₀.X₃ :=
    pushforwardSubschemeMap (show J ≤ I ⊔ J from le_sup_right)
  have hbase : u₀ ≫ g₀ = r₀ := by
    change (biprod.inr : J.pushforwardSubscheme ⟶ I.pushforwardSubscheme ⊞ J.pushforwardSubscheme) ≫
      biprod.desc (pushforwardSubschemeMap (show I ≤ I ⊔ J from le_sup_left))
        (pushforwardSubschemeMap (show J ≤ I ⊔ J from le_sup_right)) =
      pushforwardSubschemeMap (show J ≤ I ⊔ J from le_sup_right)
    exact biprod.inr_desc _ _
  let u : E.obj ⊗ J.pushforwardSubscheme ⟶ S.X₂ := T.map u₀
  let r : E.obj ⊗ J.pushforwardSubscheme ⟶ S.X₃ := T.map r₀
  have hu : u ≫ S.g = r :=
    (T.map_comp u₀ g₀).symm.trans
      (congrArg (fun z : J.pushforwardSubscheme ⟶ S₀.X₃ ↦ T.map z) hbase)
  have hr : Function.Surjective (r.app ⊤) :=
    nativeTensorClosedRestriction_surj (show J ≤ I ⊔ J from le_sup_right) E h
  have hg : Function.Surjective (S.g.app ⊤) := by
    intro y
    obtain ⟨x, hx⟩ := hr y
    have ha : u.app ⊤ ≫ S.g.app ⊤ = r.app ⊤ :=
      (Scheme.Modules.Hom.comp_app (U := (⊤ : X.Opens)) u S.g).symm.trans
        (congrArg (fun z : E.obj ⊗ J.pushforwardSubscheme ⟶ S.X₃ ↦ z.app ⊤) hu)
    have hEval : S.g.app ⊤ (u.app ⊤ x) = r.app ⊤ x :=
      ConcreteCategory.congr_hom ha x
    exact ⟨u.app ⊤ x, hEval.trans hx⟩
  have hg0 : Function.Surjective (cohomologyMap S.g 0) := by
    intro z
    obtain ⟨x, hx⟩ := hg (cohomologyZeroEquiv S.X₃ z)
    refine ⟨(cohomologyZeroEquiv S.X₂).symm x, (cohomologyZeroEquiv S.X₃).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply, hx]
  have hfirst : Subsingleton (Cohomology S.X₁ 1) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := cohomologyδ_surjective hS 0 1 rfl hmid x
    exact (exact_cohomologyMap_cohomologyδ hS 0 1 rfl y).mpr (hg0 y)
  exact ((I ⊓ J).subsingleton_cohomology_tensor_pushforwardSubscheme_iff E 1).mp hfirst

theorem actual_native_rational_end_peel_HOne
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I J : X.IdealSheafData) (L : InvertibleSheaf X)
    [J.subscheme.Over (Spec (.of k))]
    [IsProper (J.subscheme ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k))]
    [GeometricallyConnected (J.subscheme ↘ Spec (.of k))]
    (hgenus : Module.finrank k (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) = 0)
    (s : Spec (.of k) ⟶ J.subscheme) (hs : s ≫ (J.subscheme ↘ Spec (.of k)) = 𝟙 _)
    (e : (I ⊔ J).subscheme ≅ s.ker.subscheme)
    (he : e.hom ≫ s.ker.subschemeι = inclusion (show J ≤ I ⊔ J from le_sup_right))
    (hOld : Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 1))
    (hdeg : 0 ≤ ((InvertibleSheaf.pullback J.subschemeι).obj L).eulerDegree k) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (I ⊓ J).subschemeι).obj L.obj) 1) := by
  let M := L.obj
  let LJ := (InvertibleSheaf.pullback J.subschemeι).obj L
  have hEnd := actual_native_genus_zero_nonnegative_line_endpoint_surjective k hgenus s hs LJ hdeg
  have hJ : Subsingleton (Cohomology ((Scheme.Modules.pullback J.subschemeι).obj M) 1) := by
    change Subsingleton (Cohomology ((Scheme.Modules.pullback J.subschemeι).obj L.obj) 1)
    rw [← InvertibleSheaf.pullback_obj_obj J.subschemeι L]
    exact hEnd.1
  have hPoint : Function.Surjective
      ((nativePushPullLineUnit s.ker.subschemeι ((Scheme.Modules.pullback J.subschemeι).obj M)).app ⊤) := by
    change Function.Surjective
      ((nativePushPullLineUnit s.ker.subschemeι ((Scheme.Modules.pullback J.subschemeι).obj L.obj)).app ⊤)
    rw [← InvertibleSheaf.pullback_obj_obj J.subschemeι L]
    exact hEnd.2.2
  have hSeam := nativeUnit_top_surj_of_sourceIso e s.ker.subschemeι
    ((Scheme.Modules.pullback J.subschemeι).obj M) hPoint
  rw [he] at hSeam
  have hRes : Function.Surjective
      ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤) :=
    nativeTriangle_top_surj_of_endpoint J.subschemeι (inclusion (show J ≤ I ⊔ J from le_sup_right))
      (I ⊔ J).subschemeι (inclusion_subschemeι _) M hSeam
  exact nativeUnion_HOne_zero_of_actual_endpoint k I J
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) hOld hJ hRes

end
end EPI.NativeRationalChainPeel
