import EPIPaperICommonFastModelLiftGenerators
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Morphisms.Contraction

/-! I, §7.3. Descend a line bundle from frames around exceptional fibres. -/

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
/-! I, §7.3. Preimage frames and invertibility of the direct image under a contraction. -/
open TopologicalSpace
variable (f : X ⟶ Y) [IsContraction f] (B : InvertibleSheaf X)

/-- A line bundle with trivializations over inverse images of a cover. -/
def FramedOver (f : X ⟶ Y) (T : LineBundleClass X) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ LineBundleClass.pullback (f ⁻¹ᵁ U).ι T = 1

theorem direct_trivial (U : Y.Opens)
    (e : LineBundleClass.pullback (f ⁻¹ᵁ U).ι (LineBundleClass.mk B) = 1) :
    Nonempty (_root_.SheafOfModules.unit U.toScheme.ringCatSheaf ≅
      ((Scheme.Modules.pushforward f).obj B.obj).restrict U.ι) := by
  let g := f ∣_ U
  let i := (f ⁻¹ᵁ U).ι
  have c : IsPullback i g f U.ι := (isPullback_morphismRestrict f U).flip
  rw [pullback_mk] at e
  obtain ⟨a⟩ := mk_eq_mk_iff.mp (e.trans mk_trivial.symm)
  have := isIso_pushforwardBaseChange_app c B.obj
  have hg := g.isIso_unitToPushforwardObjUnit_of_isIso_app (fun _ => inferInstance)
  let m : 𝟙_ U.toScheme.Modules ≅
      (Scheme.Modules.pushforward g).obj (𝟙_ (f ⁻¹ᵁ U).toScheme.Modules) :=
    @asIso _ _ _ _ _ hg
  rw [InvertibleSheaf.pullback_obj_obj,InvertibleSheaf.trivial_obj] at a
  let n : 𝟙_ (f ⁻¹ᵁ U).toScheme.Modules ≅ (Scheme.Modules.pullback i).obj B.obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ a.symm
  exact ⟨m ≪≫ (Scheme.Modules.pushforward g).mapIso n ≪≫
    (asIso ((pushforwardBaseChange c.toCommSq).app B.obj)).symm ≪≫
    ((restrictFunctorIsoPullback U.ι).app _).symm⟩

theorem direct_invertible (e : FramedOver f (LineBundleClass.mk B)) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
      ((Scheme.Modules.pushforward f).obj B.obj) := by
  choose U m h using e
  apply SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
  refine ⟨Y,U,IsOpenCover.mk (top_unique ?_),fun y => direct_trivial f B (U y) (h y)⟩
  intro y _
  exact (le_iSup U y) (m y)
end

section
/-! I, §7.3. The evaluation map reaches a local generator at every point. -/
open TopologicalSpace
variable (f : X ⟶ Y) [IsContraction f] (B : InvertibleSheaf X)

omit [IsContraction f] in
theorem adjunction_eval (M : X.Modules) (U : Y.Opens)
    (s : Γ(M,f ⁻¹ᵁ U)) :
    ((pullbackPushforwardAdjunction f).counit.app M).app (f ⁻¹ᵁ U)
      (f.pullbackSections ((Scheme.Modules.pushforward f).obj M) U s) = s := by
  let A := (Scheme.Modules.pushforward f).obj M
  let z : Γ(A,U) := s
  have a := congrArg (fun q : A ⟶ A => q.app U z)
    ((pullbackPushforwardAdjunction f).right_triangle_components M)
  exact a

omit [IsContraction f] in
theorem adjunction_epi (h : FramedOver f (LineBundleClass.mk B)) :
    Epi ((pullbackPushforwardAdjunction f).counit.app B.obj) := by
  apply Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul
  intro x
  obtain ⟨U,m,e⟩ := h (f x)
  obtain ⟨s,hs⟩ := (B.pullback_ι_mk_eq_one_iff (f ⁻¹ᵁ U)).mp e
  refine ⟨f ⁻¹ᵁ U,m,f.pullbackSections ((Scheme.Modules.pushforward f).obj B.obj) U s,?_⟩
  intro W i
  have a : ((pullbackPushforwardAdjunction f).counit.app B.obj).app (f ⁻¹ᵁ U)
      (f.pullbackSections ((Scheme.Modules.pushforward f).obj B.obj) U s) = s :=
    adjunction_eval f B.obj U s
  rw [a]
  exact surjective_smul_of_le_nonvanishingLocus (M:=B.obj) (s:=B.obj.presheaf.map i.op s) (by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl ((leOfHom i).trans hs))
end

section
/-! I, §7.3. Descent by the direct image and evaluation, without formal functions. -/
open TopologicalSpace
variable (f : X ⟶ Y) [IsContraction f] (B : InvertibleSheaf X)

theorem direct_descends (T : LineBundleClass X) (h : FramedOver f T) :
    ∃ L : LineBundleClass Y, LineBundleClass.pullback f L = T := by
  obtain ⟨A,rfl⟩ := LineBundleClass.mk_surjective T
  have a := direct_invertible f A h
  let N : InvertibleSheaf Y := ⟨(Scheme.Modules.pushforward f).obj A.obj,a⟩
  have := adjunction_epi f A h
  let c : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj A.obj) ⟶ A.obj :=
    (pullbackPushforwardAdjunction f).counit.app A.obj
  have : Epi c := this
  have i := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible c
  refine ⟨LineBundleClass.mk N,?_⟩
  rw [pullback_mk,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj]
  exact ⟨@asIso _ _ _ _ _ i⟩

omit [IsContraction f] in
theorem trivial_below (T : LineBundleClass X) {U V : X.Opens}
    (h : LineBundleClass.pullback U.ι T = 1) (e : V ≤ U) :
    LineBundleClass.pullback V.ι T = 1 := by
  rw [← X.homOfLE_ι e,← LineBundleClass.pullback_comp,h,LineBundleClass.pullback_one]
end

section
/-! I, §7.3. A frame around a fibre gives a frame over a neighbourhood of its image. -/
open TopologicalSpace
variable (f : X ⟶ Y) [IsContraction f] (B : InvertibleSheaf X)

theorem frame_near_fibre (T : LineBundleClass X) (y : Y)
    (U : X.Opens) (h : ∀ x : X, f x = y → x ∈ U)
    (e : LineBundleClass.pullback U.ι T = 1) :
    ∃ V : Y.Opens, y ∈ V ∧ LineBundleClass.pullback (f ⁻¹ᵁ V).ι T = 1 := by
  let V : Y.Opens := ⟨(f '' (U : Set X)ᶜ)ᶜ,(f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V,?_,trivial_below T e ?_⟩
  · rintro ⟨x,hx,b⟩
    exact hx (h x b)
  intro p t
  by_contra m
  exact (show f p ∈ V from t) ⟨p,m,rfl⟩

theorem frame_near_singleton (T : LineBundleClass X) (y : Y) (p : X)
    (u : ∀ x : X, f x = y → x = p) :
    ∃ V : Y.Opens, y ∈ V ∧ LineBundleClass.pullback (f ⁻¹ᵁ V).ι T = 1 := by
  obtain ⟨D,rfl⟩ := LineBundleClass.mk_surjective T
  obtain ⟨U,t,e⟩ := exists_mem_trivialization D.obj p
  refine frame_near_fibre f _ y U (fun x h => (u x h).symm ▸ e)
    ((D.pullback_ι_mk_eq_one_iff U).mpr ?_)
  exact ⟨trivializationGenerator D.obj t,(nonvanishingLocus_trivializationGenerator t).ge⟩

omit [IsContraction f] in
theorem above_square {p : C ⟶ Y} {b : C ⟶ Z} {π : Y ⟶ S} {i : Z ⟶ S}
    (q : IsPullback p b π i) {y : Y} {z : Z} (h : π y = i z) : ∃ a : C, p a = y := by
  obtain ⟨u,e,_⟩ := Scheme.Pullback.exists_preimage_pullback y z h
  exact ⟨q.isoPullback.inv u,(congrArg (fun f => f u)
    q.isoPullback_inv_fst).trans e⟩
end

section
/-! I, §7.3. For a proper model over a local base, test preimage frames just over the special fibre. -/
open TopologicalSpace
variable (f : X ⟶ Y) [IsContraction f] (B : InvertibleSheaf X)

omit [IsContraction f] in
theorem FramedOver.of_special {p : C ⟶ Y} {b : C ⟶ Z} {π : Y ⟶ S} {i : Z ⟶ S}
    [IsProper π] (q : IsPullback p b π i)
    (z : Z) (u : ∀ t : S, t ⤳ i z) (T : LineBundleClass X)
    (a : ∀ x : C, ∃ V : Y.Opens, p x ∈ V ∧ LineBundleClass.pullback (f ⁻¹ᵁ V).ι T = 1) :
    FramedOver f T := by
  intro y
  obtain ⟨y',s,e⟩ := π.isClosedMap.specializingMap.closure_singleton_subset y
    (specializes_iff_mem_closure.mp (u (π y)))
  obtain ⟨x,h⟩ := above_square q e
  obtain ⟨V,m,r⟩ := a x
  rw [h] at m
  exact ⟨V,(specializes_iff_mem_closure.mpr s).mem_open V.isOpen m,r⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
