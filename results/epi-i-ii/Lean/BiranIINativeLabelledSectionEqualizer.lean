import EPIActualNativeModuleCommonImage

/-! Local-to-global equalizer on the actual Scheme.Modules site.
The legs remain individual labelled native morphisms; no alternate
projective scheme or unrelated section data is installed. -/
namespace BiranII.NativeLabelledSectionEqualizer
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {X : Scheme.{u}} {ι : Type w}
variable {T A : X.Modules} {B : ι → X.Modules}
variable (a : T ⟶ A) (b : ∀ i, T ⟶ B i)

def nativeJointSectionMap (U : X.Opens) :
    Γ(T,U) → Γ(A,U) × (∀ i : ι, Γ(B i,U)) :=
  fun z => (a.app U z,fun i => (b i).app U z)

theorem actual_native_joint_section_injective_of_cofinal
    (hLocal : ∀ (W : X.Opens) (x : W),
      ∃ (V : X.Opens) (_ : V ⟶ W), x.val ∈ V ∧
        Function.Injective (nativeJointSectionMap a b V))
    (U : X.Opens) : Function.Injective (nativeJointSectionMap a b U) := by
  classical
  intro z z' hz
  choose V j hx hInj using hLocal U
  have hCover : U ≤ ⨆ x : U, V x := fun x hx' =>
    Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨T.presheaf,T.isSheaf⟩
  refine F.eq_of_locally_eq' V U j hCover z z' fun x => hInj x ?_
  have hFirst : a.app U z = a.app U z' := congrArg Prod.fst hz
  have hOther (i : ι) : (b i).app U z = (b i).app U z' := congrFun (congrArg Prod.snd hz) i
  exact Prod.ext ((EPI.NativeSectionNaturality.app_restrict a (j x) z).trans
      ((congrArg (A.presheaf.map (j x).op).hom hFirst).trans
        (EPI.NativeSectionNaturality.app_restrict a (j x) z').symm))
    (funext fun i => (EPI.NativeSectionNaturality.app_restrict (b i) (j x) z).trans
      ((congrArg ((B i).presheaf.map (j x).op).hom (hOther i)).trans
        (EPI.NativeSectionNaturality.app_restrict (b i) (j x) z').symm))

private theorem read_two_restrictions {T' A' : X.Modules} (f : T' ⟶ A')
    {W V U : X.Opens} (j : W ⟶ V) (k : V ⟶ U)
    (z : Γ(T',V)) (s : Γ(A',U)) (h : f.app V z = A'.presheaf.map k.op s) :
    f.app W (T'.presheaf.map j.op z) = A'.presheaf.map (j ≫ k).op s :=
  (EPI.NativeSectionNaturality.app_restrict f j z).trans
    ((congrArg (A'.presheaf.map j.op).hom h).trans
      (ConcreteCategory.congr_hom (A'.presheaf.map_comp k.op j.op) s).symm)

theorem actual_native_labelled_section_lift_of_cofinal
    (hInj : ∀ U : X.Opens, Function.Injective (nativeJointSectionMap a b U))
    (U : X.Opens) (s : Γ(A,U)) (t : ∀ i : ι, Γ(B i,U))
    (hLocal : ∀ x : U, ∃ (V : X.Opens) (j : V ⟶ U), x.val ∈ V ∧
      ∃ z : Γ(T,V), nativeJointSectionMap a b V z =
        (A.presheaf.map j.op s,fun i => (B i).presheaf.map j.op (t i))) :
    ∃! z : Γ(T,U), nativeJointSectionMap a b U z = (s,t) := by
  classical
  choose V j hx z hz using hLocal
  have hCover : U ≤ ⨆ x : U, V x := fun x hx' =>
    Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  have hA (x : U) : a.app (V x) (z x) = A.presheaf.map (j x).op s :=
    congrArg Prod.fst (hz x)
  have hB (x : U) (i : ι) : (b i).app (V x) (z x) =
      (B i).presheaf.map (j x).op (t i) :=
    congrFun (congrArg Prod.snd (hz x)) i
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨T.presheaf,T.isSheaf⟩
  obtain ⟨q,hq,_⟩ : ∃! q : Γ(T,U), ∀ x : U, T.presheaf.map (j x).op q = z x :=
    F.existsUnique_gluing' V U j hCover z fun x y => by
      let W := V x ⊓ V y
      let l : W ⟶ V x := homOfLE inf_le_left
      let r : W ⟶ V y := homOfLE inf_le_right
      change T.presheaf.map l.op (z x) = T.presheaf.map r.op (z y)
      apply hInj W
      have e : l ≫ j x = r ≫ j y := Subsingleton.elim _ _
      refine Prod.ext ?_ (funext fun i => ?_)
      · exact (read_two_restrictions a l (j x) (z x) s (hA x)).trans
          ((congrArg (fun k : W ⟶ U => A.presheaf.map k.op s) e).trans
            (read_two_restrictions a r (j y) (z y) s (hA y)).symm)
      · exact (read_two_restrictions (b i) l (j x) (z x) (t i) (hB x i)).trans
          ((congrArg (fun k : W ⟶ U => (B i).presheaf.map k.op (t i)) e).trans
            (read_two_restrictions (b i) r (j y) (z y) (t i) (hB y i)).symm)
  have hQa : a.app U q = s := by
    let FA : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨A.presheaf,A.isSheaf⟩
    refine FA.eq_of_locally_eq' V U j hCover _ _ fun x => ?_
    exact (EPI.NativeSectionNaturality.app_restrict a (j x) q).symm.trans
      ((congrArg (a.app (V x)).hom (hq x)).trans (hA x))
  have hQb (i : ι) : (b i).app U q = t i := by
    let FB : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨(B i).presheaf,(B i).isSheaf⟩
    refine FB.eq_of_locally_eq' V U j hCover _ _ fun x => ?_
    exact (EPI.NativeSectionNaturality.app_restrict (b i) (j x) q).symm.trans
      ((congrArg ((b i).app (V x)).hom (hq x)).trans (hB x i))
  have hQ : nativeJointSectionMap a b U q = (s,t) := Prod.ext hQa (funext hQb)
  exact ⟨q,hQ,fun q' hQ' => hInj U (hQ'.trans hQ.symm)⟩

end
end BiranII.NativeLabelledSectionEqualizer
