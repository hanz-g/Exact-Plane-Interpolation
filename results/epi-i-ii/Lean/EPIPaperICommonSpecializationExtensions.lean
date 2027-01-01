import EPIPaperICommonSpecializationCohomology
import EPIEllipticExtensionPush
import EPIExtensionClassification
import EPIExtensionTwist
import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
import EPIConormalExtensionClass

/-! I, §6. Lift any line extension from a projective special curve. The comparison on the middle term commutes with the prescribed end maps. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! Push an extension on its left term. The boundary class is transported by the induced map on H¹ with the quotient trivialized. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
variable {X : Scheme.{u}} {A B D Q : X.Modules} {F : X.Modules ≌ X.Modules}
    (s : unitLine X ≅ F.functor.obj B)

theorem push_class (R : ExtRow A B) (f : A ⟶ D) :
    cohomologyMap (F.functor.map f) 1 (R.boundary s) = (R.push f).boundary s := by
  let m : R.E ⟶ (R.push f).E := Limits.pushout.inl R.i f
  have hi : f ≫ (R.push f).i = R.i ≫ m := Limits.pushout.condition.symm
  have hp : m ≫ (R.push f).p = R.p := R.left_push f
  let a : R.sc.map F.functor ⟶ (R.push f).sc.map F.functor :=
    ShortComplex.homMk (F.functor.map f) (F.functor.map m) (𝟙 (F.functor.obj B))
      (((F.functor.map_comp _ _).symm.trans (congrArg F.functor.map hi)).trans
        (F.functor.map_comp _ _))
      (((F.functor.map_comp _ _).symm.trans (congrArg F.functor.map hp)).trans
        (Category.comp_id _).symm)
  have h := cohomologyδ_naturality (R.short.map_of_exact F.functor)
    ((R.push f).short.map_of_exact F.functor) a 0 1 rfl (ExtRow.generator s)
  change cohomologyMap (F.functor.map f) 1 (R.boundary s) =
    cohomologyδ ((R.push f).short.map_of_exact F.functor) 0 1 rfl
      (cohomologyMap (𝟙 (F.functor.obj B)) 0 (ExtRow.generator s)) at h
  rw [cohomologyMap_id] at h
  exact h

include s in
theorem lift_ends (f : A ⟶ D) (g : B ⟶ Q)
    (h : Function.Surjective (cohomologyMap (F.functor.map f) 1)) (R : ExtRow D Q) :
    ∃ (S : ExtRow A B) (m : S.E ⟶ R.E), S.i ≫ m = f ≫ R.i ∧ m ≫ R.p = S.p ≫ g := by
  obtain ⟨x,hx⟩ := h ((R.along g).boundary s)
  obtain ⟨S,rfl⟩ := ExtRow.onto s A x
  obtain ⟨e,hi,hp⟩ := (ExtRow.same_iff s (S.push f) (R.along g)).mpr
    ((push_class s S f).symm.trans hx)
  let k : S.E ⟶ (S.push f).E := Limits.pushout.inl S.i f
  let l : (R.along g).E ⟶ R.E := Limits.pullback.fst R.p g
  have hk : S.i ≫ k = f ≫ (S.push f).i := Limits.pushout.condition
  have hl : (R.along g).i ≫ l = R.i := R.into_fst g
  have hz : l ≫ R.p = (R.along g).p ≫ g := Limits.pullback.condition
  have hw : k ≫ (S.push f).p = S.p := S.left_push f
  refine ⟨S,k ≫ e.hom ≫ l,?_,?_⟩
  · rw [← Category.assoc,hk,Category.assoc,← Category.assoc _ e.hom,hi,hl]
  rw [Category.assoc,Category.assoc,hz,← Category.assoc e.hom,hp,← Category.assoc,hw]
end

section
/-! An adjoint comparison fixing both ends identifies the pulled-back extension. Right exactness alone suffices for the left adjoint. -/
universe v v' u'
open CategoryTheory.Limits
theorem adjoint_row {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    {F : C ⥤ D} [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]
    {G : D ⥤ C} (r : F ⊣ G) {A B : C} (S : ExtRow A B) (R : ExtRow (F.obj A) (F.obj B))
    (m : S.E ⟶ G.obj R.E)
    (hi : S.i ≫ m = r.unit.app A ≫ G.map R.i) (hp : m ≫ G.map R.p = S.p ≫ r.unit.app B) :
    ∃ e : F.obj S.E ≅ R.E, F.map S.i ≫ e.hom = R.i ∧ e.hom ≫ R.p = F.map S.p := by
  let v := (r.homEquiv S.E R.E).symm m
  have hv : (r.homEquiv S.E R.E) v = m := Equiv.apply_symm_apply _ _
  have h₁ : F.map S.i ≫ v = R.i := by
    apply (r.homEquiv A R.E).injective
    rw [r.homEquiv_naturality_left,hv,hi,r.homEquiv_unit]
  have h₂ : v ≫ R.p = F.map S.p := by
    apply (r.homEquiv S.E (F.obj B)).injective
    rw [r.homEquiv_naturality_right,hv,hp,r.homEquiv_unit]
    exact r.unit.naturality S.p
  have h := S.map_short_of_mono F (mono_of_mono_fac h₁)
  let w : S.sc.map F ⟶ R.sc := ShortComplex.homMk (𝟙 (F.obj A)) v (𝟙 (F.obj B))
    ((Category.id_comp _).trans h₁.symm) (h₂.trans (Category.comp_id _).symm)
  have : IsIso w.τ₁ := inferInstanceAs (IsIso (𝟙 (F.obj A)))
  have : IsIso w.τ₃ := inferInstanceAs (IsIso (𝟙 (F.obj B)))
  have : IsIso v := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ w h R.short
  exact ⟨asIso v,h₁,h₂⟩
end

section
/-! A surjective restriction on twisted cohomology lifts every extension on the same closed fibre, with prescribed end terms and prescribed maps. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting BiranII.NativeClosedLineDiagram
variable {X C : Scheme.{u}} {A B : X.Modules} (i : C ⟶ X) [IsClosedImmersion i]
  {F : X.Modules ≌ X.Modules} (s : unitLine X ≅ F.functor.obj B)

def push_row {D E : C.Modules} (R : ExtRow D E) :
    ExtRow ((pushforward i).obj D) ((pushforward i).obj E) where
  E := (pushforward i).obj R.E
  i := (pushforward i).map R.i
  p := (pushforward i).map R.p
  w := (R.sc.map (pushforward i)).zero
  short := by
    have := Functor.preservesFiniteColimits_of_preservesHomology (pushforward i)
    exact R.short.map_of_exact (pushforward i)

include s in
theorem lift_row_of_onto
    (h : Function.Surjective (cohomologyMap (F.functor.map (nativePushPullLineUnit i A)) 1))
    (R : ExtRow ((pullback i).obj A) ((pullback i).obj B)) :
    ∃ (S : ExtRow A B) (e : (pullback i).obj S.E ≅ R.E),
      (pullback i).map S.i ≫ e.hom = R.i ∧ e.hom ≫ R.p = (pullback i).map S.p := by
  obtain ⟨S,m,hi,hp⟩ := lift_ends s (nativePushPullLineUnit i A) (nativePushPullLineUnit i B)
    h (push_row i R)
  exact ⟨S,adjoint_row (pullbackPushforwardAdjunction i) S R m hi hp⟩
end

section
/-! Any extension of the two prescribed lines on the special fibre lifts on a proper flat power-series family. Its pullback realizes the given exact sequence, including the two maps. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
open Scheme.IdealSheafData
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include a
open EPI.ActualNormalConnecting BiranII.NativeClosedLineDiagram MonoidalCategory
variable [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
include hc

set_option maxRecDepth 4500 in
theorem lift_line_extension (A B : InvertibleSheaf Y)
    (R : ExtRow ((pullback i).obj A.obj) ((pullback i).obj B.obj)) :
    ∃ (S : ExtRow A.obj B.obj) (e : (pullback i).obj S.E ≅ R.E),
      (pullback i).map S.i ≫ e.hom = R.i ∧ e.hom ≫ R.p = (pullback i).map S.p := by
  have : IsClosedImmersion i := closed_immersion a
  let F := B.tensorRightDualEquivalence
  have l : isFiniteLocallyFree Y A.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree Y).obj A).property
  have ft : isFiniteLocallyFree Y (F.functor.obj A.obj) :=
    ((InvertibleSheaf.toFiniteLocallyFree Y).obj (A ⊗ B.dual)).property
  have v : Subsingleton (Cohomology (F.functor.obj A.obj) 2) :=
    (lift_on_curve a hc _ ft).1
  let τ := baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X
  obtain ⟨z,h⟩ := closed_sequence A.obj i l τ (trait_generator a)
    (actual_native_DVR_flat_parameter_regular K)
  refine lift_row_of_onto i (F:=F) (LineExtension.trivialization B) ?_ R
  exact cohomologyMap_surjective (h.map_of_exact F.functor) 1 2 rfl v
end

end
end EPI.FastChain.Specialization
