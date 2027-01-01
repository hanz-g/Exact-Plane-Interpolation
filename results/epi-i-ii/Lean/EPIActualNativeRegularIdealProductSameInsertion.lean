import EPIActualNativeRegularIdealPullbackAtlases
import EPIActualNativePulledIdealGeneratorFrameBasis
import EPIActualIdealTimesModuleRegularFrame

/-! Compare the actual ideal-times-ideal module and the actual product
ideal module by the exact common inclusion into the structure module.
There are two actual regular-principal atlases, not an assumed global
trivialization or a replacement tensor model. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealProductSameInsertion
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.SchemeActualIdealTimesModule EPI.ActualIdealRegularFrame EPI.ActualIdealTimesRegularFrame
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualOpenModuleFrame EPI.ActualModulePointwiseLift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev P {X : Scheme.{u}} (I J : X.IdealSheafData) : X.Modules :=
  (idealTimesModule I J.sheaf).toSheafOfModules
private abbrev q {X : Scheme.{u}} (I J : X.IdealSheafData) : P I J ⟶ O X :=
  inclusion I J.sheaf ≫ J.sheafι

private theorem regular_principal_on_smaller_affine_full {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (h : V.val ≤ U.val) (a : Γ(X,U.val))
    (ha : IsRegular a) (hI : I.ideal U = Ideal.span (Set.singleton a)) :
    ∃ b : Γ(X,V.val), IsRegular b ∧ I.ideal V = Ideal.span (Set.singleton b) := by
  let f := X.presheaf.map (homOfLE h).op
  let b := f a
  have hb : I.ideal V = Ideal.span (Set.singleton b) :=
    (I.map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) hI).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  obtain ⟨c,hc,hcI⟩ := regularPrincipal_affine_shrink I U V h a ha.left hI
  exact ⟨b,regular_of_regular_mem_principal hc
    ((congrArg (fun L : Ideal Γ(X,V.val) => c ∈ L) hb).mp hcI),hb⟩

private theorem cofinal_regular_product_generator {X : Scheme.{u}} (I J : X.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hJ : RegularPrincipalAroundEveryPoint J)
    (T : X.Opens) (x : T) :
    ∃ (U : X.affineOpens) (_ : U.val ≤ T), x.val ∈ U.val ∧
      ∃ (s : Γ(P I J,U.val)) (a : Γ(X,U.val)),
        Function.Surjective (fun r : Γ(X,U.val) => r • s) ∧
        (q I J).app U.val s = a ∧ (I*J).ideal U = Ideal.span (Set.singleton a) := by
  obtain ⟨A,hA,a₀,ha₀,hIA⟩ := hI x.val
  obtain ⟨B,hB,b₀,hb₀,hJB⟩ := hJ x.val
  let V := (T ⊓ A.val) ⊓ B.val
  have hx : x.val ∈ V := ⟨⟨x.property,hA⟩,hB⟩
  obtain ⟨U,hUa,hU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let U' : X.affineOpens := ⟨U,hUa⟩
  obtain ⟨a,ha,hIA'⟩ := regular_principal_on_smaller_affine_full I A U'
    (hUV.trans (inf_le_left.trans inf_le_right)) a₀ ha₀ hIA
  obtain ⟨b,hb,hJB'⟩ := regular_principal_on_smaller_affine_full J B U'
    (hUV.trans inf_le_right) b₀ hb₀ hJB
  let eJ := generatorOpenIso J U' b hb.left hJB' U le_rfl
  obtain ⟨s,hs,hBasis⟩ := exists_actualIdealTimesModule_regular_frame I J.sheaf U' a ha.left hIA' eJ
  have hSec : ambientCompatibleFrameSection J.sheaf U eJ = generatorSection J U' b hJB' :=
    actual_native_generatorOpenIso_ambient_section_eq J U' b hb.left hJB'
  let p : P I J ⟶ J.sheaf := inclusion I J.sheaf
  have hCoeff : (q I J).app U s = a*b := by
    change J.sheafι.app U (p.app U s) = _
    exact (congrArg (J.sheafι.app U).hom hs).trans
      ((J.sheafι.app_smul a (ambientCompatibleFrameSection J.sheaf U eJ)).trans
        (congrArg (fun y : Γ(X,U) => a*y)
          ((congrArg (J.sheafι.app U).hom hSec).trans (J.sheafι_app_sectionMk _ _))))
  have hd : (I*J).ideal U' = Ideal.span (Set.singleton (a*b)) := by
    change I.ideal U' * J.ideal U' = _
    rw [hIA',hJB']
    exact Ideal.span_singleton_mul_span_singleton a b
  have hGen := hBasis U le_rfl
  let j : U ⟶ U := homOfLE le_rfl
  have hId : j = 𝟙 U := Subsingleton.elim _ _
  have h : (P I J).presheaf.map j.op s = s := by
    rw [hId,op_id]
    exact ConcreteCategory.congr_hom ((P I J).presheaf.map_id (op U)) s
  change Function.Bijective (fun r : Γ(X,U) => r • (P I J).presheaf.map j.op s) at hGen
  rw [h] at hGen
  exact ⟨U',hUV.trans (inf_le_left.trans inf_le_left),hU,s,a*b,hGen.surjective,hCoeff,hd⟩

theorem exists_actual_native_regular_ideal_times_ideal_same_insertion
    {X : Scheme.{u}} (I J : X.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hJ : RegularPrincipalAroundEveryPoint J) :
    ∃ e : P I J ≅ (I*J).sheaf, e.hom ≫ (I*J).sheafι = q I J := by
  let f := q I J
  let g := (I*J).sheafι
  have hf (U : X.Opens) : Function.Injective (f.app U) :=
    (J.sheafι_app_injective U).comp (inclusion_app_injective I J.sheaf U)
  have hg (U : X.Opens) : Function.Injective (g.app U) := (I*J).sheafι_app_injective U
  refine native_iso_of_mutual_local_image f g hf hg ?_ ?_
  · intro T z x
    obtain ⟨U,hUT,hx,s,a,hBasis,hCoeff,hIJ⟩ := cofinal_regular_product_generator I J hI hJ T x
    let j : U.val ⟶ T := homOfLE hUT
    obtain ⟨r,hr⟩ := hBasis ((P I J).presheaf.map j.op z)
    let y : Γ(X,U.val) := f.app U.val ((P I J).presheaf.map j.op z)
    have hy : y = r*a :=
      (congrArg (f.app U.val).hom hr.symm).trans
        ((f.app_smul r s).trans (congrArg (fun w : Γ(X,U.val) => r*w) hCoeff))
    have hm : y ∈ (I*J).ideal U :=
      (congrArg (fun L : Ideal Γ(X,U.val) => y ∈ L) hIJ).mpr
        (Ideal.mem_span_singleton'.mpr ⟨r,hy.symm⟩)
    let h' : y ∈ (I*J).sections U.val := ((I*J).sections_eq_ideal U).symm ▸ hm
    exact ⟨U.val,j,hx,(I*J).sectionMk y h',
      ((I*J).sheafι_app_sectionMk y h').trans (ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) z)⟩
  · intro T z x
    obtain ⟨U,hUT,hx,s,a,hBasis,hCoeff,hIJ⟩ := cofinal_regular_product_generator I J hI hJ T x
    let j : U.val ⟶ T := homOfLE hUT
    let b := (I*J).sheaf.presheaf.map j.op z
    let y : Γ(X,U.val) := g.app U.val b
    have hy : y ∈ (I*J).ideal U := ((I*J).sections_eq_ideal U) ▸ (I*J).sheafι_app_mem U.val b
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp
      ((congrArg (fun L : Ideal Γ(X,U.val) => y ∈ L) hIJ).mp hy)
    exact ⟨U.val,j,hx,r • s, (f.app_smul r s).trans
      ((congrArg (fun w : Γ(X,U.val) => r*w) hCoeff).trans
        (hr.trans (ConcreteCategory.congr_hom (g.mapPresheaf.naturality j.op) z)))⟩

end EPI.ActualNativeRegularIdealProductSameInsertion
