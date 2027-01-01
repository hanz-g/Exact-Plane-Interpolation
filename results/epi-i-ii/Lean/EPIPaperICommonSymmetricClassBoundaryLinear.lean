import EPIPaperICommonSymmetricExtensionSpace
import EPIPaperICommonSymmetricThreeByThree

/-! The actual twisted boundary is a linear function of the original extension class -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
open EPI.Incidence.Coble.CurveEuler

section
/-! Naturality of the connecting map and affine dependence after twisting by an ideal -/
include P in
theorem along_boundary (x : Cohomology (V ⊗ J.sheaf) 0) :
    let _ := twist_equiv P
    cohomologyδBaseLinear K X ((D.along b).short.map_of_exact (tensorRight J.sheaf)) 0 1 rfl x =
      cohomologyδBaseLinear K X (D.short.map_of_exact (tensorRight J.sheaf)) 0 1 rfl
        (cohomologyMapBaseLinear K X (b ▷ J.sheaf) 0 x) := by
  intro _inst
  let F := tensorRight J.sheaf
  let S := D.along b
  let φ : S.sc.map F ⟶ D.sc.map F := ShortComplex.homMk
    (𝟙 (F.obj A)) (F.map (first D b)) (F.map b)
    ((Category.id_comp _).trans ((congrArg F.map (D.into_fst b).symm).trans (F.map_comp _ _)))
    (((F.map_comp _ _).symm.trans (congrArg F.map Limits.pullback.condition)).trans
      (F.map_comp _ _))
  have h := cohomologyδ_naturality (S.short.map_of_exact F) (D.short.map_of_exact F) φ 0 1 rfl x
  change cohomologyMap (𝟙 (F.obj A)) 1 _ = _ at h
  rw [cohomologyMap_id] at h
  exact h

include P in
theorem cohomology_slide (t : K) (x : Cohomology (V ⊗ J.sheaf) 0) :
    cohomologyMapBaseLinear K X (slide c b t ▷ J.sheaf) 0 x =
      cohomologyMapBaseLinear K X (b ▷ J.sheaf) 0 x +
        t • cohomologyMapBaseLinear K X (c ▷ J.sheaf) 0 x := by
  let e := cohomologyZeroBaseLinearEquiv K X (T ⊗ J.sheaf)
  apply e.injective
  rw [map_add,e.map_smul]
  unfold e
  rw [cohomologyZeroBaseLinearEquiv_naturality,cohomologyZeroBaseLinearEquiv_naturality,
    cohomologyZeroBaseLinearEquiv_naturality,linear_twist_slide P b c]
end

section
/-! The full restricted boundary varies linearly in the pole coefficients -/
theorem obstruction_slide (t : K) :
    obstructionAt K I P (D.along (slide c b t)) =
      obstructionAt K I P (D.along b) + t • obstructionAt K I P (D.along c) := by
  let _ := twist_equiv P
  let F := tensorRight J.sheaf
  let G := cohomologyδBaseLinear K X (D.short.map_of_exact F) 0 1 rfl
  apply LinearMap.ext
  intro y
  let x := cohomologyMapBaseLinear K X (includeIdeal (V ⊗ J.sheaf) I) 0
    ((cohomologyZeroBaseLinearEquiv K X _).symm y)
  have e (a : V ⟶ T) : obstructionAt K I P (D.along a) y =
      G (cohomologyMapBaseLinear K X (a ▷ J.sheaf) 0 x) :=
    along_boundary (K:=K) P D a x
  rw [LinearMap.add_apply,LinearMap.smul_apply,e,e,e,cohomology_slide P b c t,map_add,G.map_smul]

theorem obstruction_same (S : EPI.ExtRow A T) (s : D.Same S) :
    obstructionAt K I P D = obstructionAt K I P S := by
  obtain ⟨e,k,l⟩ := s
  let F := tensorRight J.sheaf
  apply EPI.NativeProjectedFixedObstruction.actual_native_projected_fixed_obstruction_eq
    K I _ _ (F.mapIso e)
  exact ⟨(F.map_comp D.i e.hom).symm.trans (congrArg F.map k),
    (F.map_comp e.hom S.p).symm.trans (congrArg F.map l)⟩
end

section
/-! The restricted boundary descends to the original cohomology space -/
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)


def classTest (K : Type u) [Field K] [X.Over (Spec (.of K))] (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (P : J.IsEffectiveCartier) (x : Cohomology M.dual.obj 1) :
    Γ((M.obj ⊗ J.sheaf) ⊗ I.sheaf,⊤) →ₗ[K] Cohomology ((𝟙_ X.Modules) ⊗ J.sheaf) 1 :=
  obstructionAt K I P ((LineExtension.onto M x).choose)

theorem classTest_value :
    classTest K M I P (poleRowClass M R) = obstructionAt K I P R :=
  obstruction_same P I _ _ ((same_iff M _ _).mpr
    ((LineExtension.onto M (poleRowClass M R)).choose_spec))

include E in
theorem classTest_slide (w : Subsingleton (Cohomology (E.E ⊗ M.dual.obj) 1))
    (x y : Cohomology M.dual.obj 1) (t : K) :
    classTest K M I P (x + t • y) = classTest K M I P x + t • classTest K M I P y := by
  obtain ⟨u,r⟩ := presentation_surjects (M:=M) E w x
  obtain ⟨v,s⟩ := presentation_surjects (M:=M) E w y
  change poleRowClass M (E.along u) = x at r
  change poleRowClass M (E.along v) = y at s
  subst x y
  rw [← value_slide (M:=M) E u v t,classTest_value,classTest_value,classTest_value]
  exact obstruction_slide P I E u v t
end

section
/-! A linear map from extension classes to the restricted obstruction operators -/
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)


theorem exists_classLinear (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (I : X.IdealSheafData) (P : J.IsEffectiveCartier)
    (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
    (w : Subsingleton (Cohomology (E.E ⊗ M.dual.obj) 1)) :
    ∃ F : Cohomology M.dual.obj 1 →ₗ[K]
      Γ((M.obj ⊗ J.sheaf) ⊗ I.sheaf,⊤) →ₗ[K] Cohomology ((𝟙_ X.Modules) ⊗ J.sheaf) 1,
      ∀ x, F x = classTest K M I P x := by
  refine ⟨{ toFun := classTest K M I P, map_add' := ?_, map_smul' := ?_ },fun _ => rfl⟩
  · intro x y
    simpa only [one_smul] using classTest_slide (M:=M) P I E w x y (1 : K)
  · intro t x
    have y := classTest_slide (M:=M) P I E w 0 0 (1 : K)
    rw [one_smul,add_zero,one_smul] at y
    have z : classTest K M I P 0 = 0 := add_left_cancel (y.symm.trans (add_zero _).symm)
    simpa only [zero_add,z,RingHom.id_apply] using classTest_slide (M:=M) P I E w 0 x t
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
