import EPIExtensionEvaluation

/-! The connecting class completely classifies extensions, with prescribed
inclusion and projection. One injective embedding is enough for all the
classes. There is no assumption of a Cech cover or of a choice of basis. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {A B Q : X.Modules}
variable {F : X.Modules ≌ X.Modules} (s : unitLine X ≅ F.functor.obj B)
variable (R S : ExtRow A B) (D : ExtRow A Q)

def evaluate (a : B ⟶ Q) : Cohomology (F.functor.obj A) 1 :=
  cohomologyδ (D.short.map_of_exact F.functor) 0 1 rfl (read s a)

theorem boundary_natural (m : R.E ⟶ D.E) (a : B ⟶ Q)
    (hi : R.i ≫ m = D.i) (hp : m ≫ D.p = R.p ≫ a) :
    R.boundary s = D.evaluate s a := by
  let φ : R.sc.map F.functor ⟶ D.sc.map F.functor := ShortComplex.homMk
    (𝟙 (F.functor.obj A)) (F.functor.map m) (F.functor.map a)
    ((Category.id_comp _).trans ((congrArg F.functor.map hi.symm).trans (F.functor.map_comp _ _)))
    (((F.functor.map_comp _ _).symm.trans (congrArg F.functor.map hp)).trans
      (F.functor.map_comp _ _))
  have h := cohomologyδ_naturality (R.short.map_of_exact F.functor)
    (D.short.map_of_exact F.functor) φ 0 1 rfl (generator s)
  change cohomologyMap (𝟙 (F.functor.obj A)) 1 (R.boundary s) = D.evaluate s a at h
  rw [cohomologyMap_id] at h
  exact h

theorem boundary_along (a : B ⟶ Q) :
    (D.along a).boundary s = D.evaluate s a :=
  boundary_natural s (D.along a) D (Limits.pullback.fst _ _) a
    (D.into_fst a) Limits.pullback.condition

theorem boundary_of_same (h : R.Same S) : R.boundary s = S.boundary s := by
  obtain ⟨e,hi,hp⟩ := h
  refine (boundary_natural s R S e.hom (𝟙 B) hi (hp.trans (Category.comp_id _).symm)).trans ?_
  unfold evaluate
  rw [read_id]
  rfl

theorem lift_difference (a b : B ⟶ Q) (h : D.evaluate s a = D.evaluate s b) :
    ∃ t : B ⟶ D.E, t ≫ D.p = a - b := by
  have q : D.evaluate s (a-b) = 0 := by
    unfold evaluate at *
    rw [read_sub,map_sub,sub_eq_zero]
    exact h
  obtain ⟨x,hx⟩ :=
    (exact_cohomologyMap_cohomologyδ (D.short.map_of_exact F.functor) 0 1 rfl _).mp q
  obtain ⟨t,rfl⟩ := (read_bijective (M := D.E) s).2 x
  exact ⟨t,(read_bijective s).1 ((read_comp s t D.p).trans hx)⟩

theorem same_of_boundary_aux [Injective D.E] (h : R.boundary s = S.boundary s) :
    R.Same S := by
  obtain ⟨m,a,hi,hp⟩ := D.compare R
  obtain ⟨n,b,hj,hq⟩ := D.compare S
  obtain ⟨t,ht⟩ := lift_difference s D a b
    (((boundary_natural s R D m a hi hp).symm.trans h).trans (boundary_natural s S D n b hj hq))
  refine (same_along D R b (m - R.p ≫ t) ?_ ?_).trans (same_along D S b n hj hq).symm
  · rw [Preadditive.comp_sub,hi,← Category.assoc,R.w,zero_comp,sub_zero]
  · rw [Preadditive.sub_comp,hp,Category.assoc,ht,Preadditive.comp_sub,sub_sub_cancel]

theorem same_iff : R.Same S ↔ R.boundary s = S.boundary s := by
  let D := quotientRow A
  have : Injective D.E := inferInstanceAs (Injective (Injective.under A))
  exact ⟨boundary_of_same s R S,same_of_boundary_aux s R S D⟩

theorem onto (A : X.Modules) :
    Function.Surjective (fun R : ExtRow A B => R.boundary s) := by
  intro x
  let D := quotientRow A
  have : Injective D.E := inferInstanceAs (Injective (Injective.under A))
  have : Injective (D.sc.map F.functor).X₂ :=
    inferInstanceAs (Injective (F.functor.obj D.E))
  obtain ⟨y,hy⟩ :=
    cohomologyδ_surjective_of_isFlasque (D.short.map_of_exact F.functor) 0 1 rfl x
  obtain ⟨a,rfl⟩ := (read_bijective (M := cokernel (Injective.ι A)) s).2 y
  exact ⟨D.along a,(boundary_along s D a).trans hy⟩

end
end EPI.ExtRow
