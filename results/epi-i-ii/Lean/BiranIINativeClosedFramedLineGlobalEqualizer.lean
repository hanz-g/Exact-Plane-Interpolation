import BiranIINativeClosedAffineFramedLineEqualizer
import BiranIINativeLabelledSectionEqualizer

/-! Global native sections of the center fibre are determined by
the main and labelled closed components with matching restrictions
on their actual closed intersections. The chosen cofinal affine
frames pertain to this same native module. No H¹ is asserted. -/
namespace BiranII.NativeClosedFramedLineGlobalEqualizer
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineFramedRestriction
open BiranII.NativeClosedAffineFramedLineEqualizer BiranII.NativeLabelledSectionEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_closed_finite_framed_line_global_equalizer
    {X : Scheme.{u}} {ι : Type w} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (M : X.Modules)
    (hFrames : ∀ (U : X.Opens) (x : U), ∃ V : X.affineOpens, V.val ≤ U ∧ x.val ∈ V.val ∧
      ∃ s : Γ(M,V.val), ∀ K : X.IdealSheafData,
        Function.Bijective (actualClosedLineFramedValue K M V s))
    (U : X.Opens) :
    let D := ⨅ i, J i
    let A := nativePushPullLine I.subschemeι M
    let B (i : ι) := nativePushPullLine (J i).subschemeι M
    let T := nativePushPullLine (I ⊓ D).subschemeι M
    let a : T ⟶ A := actualClosedLineRestriction (show I ⊓ D ≤ I from inf_le_left) M
    let b (i : ι) : T ⟶ B i :=
      actualClosedLineRestriction ((show I ⊓ D ≤ D from inf_le_right).trans (iInf_le J i)) M
    let c (i : ι) := actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M
    let e (i : ι) := actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M
    ∀ (x : Γ(A,U)) (y : ∀ i : ι, Γ(B i,U)),
      (∀ i, (c i).app U x = (e i).app U (y i)) ↔
        ∃! z : Γ(T,U), a.app U z = x ∧ ∀ i, (b i).app U z = y i := by
  intro D A B T a b c e x y
  have hInj : ∀ W : X.Opens, Function.Injective (nativeJointSectionMap a b W) :=
    actual_native_joint_section_injective_of_cofinal a b (by
      intro W w
      obtain ⟨V,hV,hw,s,hs⟩ := hFrames W w
      exact ⟨V.val,homOfLE hV,hw,(actual_closed_affine_finite_framed_line_equalizer I J h M V s hs).1⟩)
  constructor
  · intro he
    have hLift (x₀ : U) : ∃ (V : X.Opens) (k : V ⟶ U), x₀.val ∈ V ∧
        ∃ z : Γ(T,V), nativeJointSectionMap a b V z =
          (A.presheaf.map k.op x,fun i => (B i).presheaf.map k.op (y i)) := by
      obtain ⟨V,hV,hx,s,hs⟩ := hFrames U x₀
      let k : V.val ⟶ U := homOfLE hV
      have hl (i : ι) :
          (c i).app V.val (A.presheaf.map k.op x) =
            (e i).app V.val ((B i).presheaf.map k.op (y i)) :=
        (EPI.NativeSectionNaturality.app_restrict (c i) k x).trans
          ((congrArg ((nativePushPullLine (I ⊔ J i).subschemeι M).presheaf.map k.op).hom
            (he i)).trans (EPI.NativeSectionNaturality.app_restrict (e i) k (y i)).symm)
      obtain ⟨z,h₁,h₂⟩ := ((actual_closed_affine_finite_framed_line_equalizer I J h M V s hs).2
        (A.presheaf.map k.op x) (fun i => (B i).presheaf.map k.op (y i))).mp hl
      exact ⟨V.val,k,hx,z,Prod.ext h₁ (funext h₂)⟩
    obtain ⟨z,hz,hu⟩ := actual_native_labelled_section_lift_of_cofinal a b hInj U x y hLift
    refine ⟨z,⟨congrArg Prod.fst hz,fun i => congrFun (congrArg Prod.snd hz) i⟩,?_⟩
    rintro z' ⟨h₁,h₂⟩
    exact hu z' (Prod.ext h₁ (funext h₂))
  · rintro ⟨z,⟨ha,hb⟩,_⟩ i
    let P : X.Modules := nativePushPullLine (I ⊔ J i).subschemeι M
    refine TopCat.Presheaf.IsSheaf.section_ext P.isSheaf ?_
    intro x₀ hx₀
    obtain ⟨V,hV,hx,s,hs⟩ := hFrames U ⟨x₀,hx₀⟩
    let k : V.val ⟶ U := homOfLE hV
    refine ⟨V.val,hV,hx,?_⟩
    let rz := T.presheaf.map k.op z
    have ha' : a.app V.val rz = A.presheaf.map k.op x :=
      (EPI.NativeSectionNaturality.app_restrict a k z).trans (congrArg (A.presheaf.map k.op).hom ha)
    have hb' (j : ι) : (b j).app V.val rz = (B j).presheaf.map k.op (y j) :=
      (EPI.NativeSectionNaturality.app_restrict (b j) k z).trans (congrArg ((B j).presheaf.map k.op).hom (hb j))
    have hq := ((actual_closed_affine_finite_framed_line_equalizer I J h M V s hs).2
      (A.presheaf.map k.op x) (fun j => (B j).presheaf.map k.op (y j))).mpr ⟨rz,ha',hb'⟩ i
    exact (EPI.NativeSectionNaturality.app_restrict (c i) k x).symm.trans (hq.trans (EPI.NativeSectionNaturality.app_restrict (e i) k (y i)))

end
end BiranII.NativeClosedFramedLineGlobalEqualizer
