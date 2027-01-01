import EPIPaperICommonSymmetricOpenMatchedExtension
import EPIConormalExtensionClass
import EPIPaperICommonLiftOffSupport

/-! A single pole of order twelve parametrizes degree-nine extensions linearly -/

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
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)


section
/-! Every extension with fixed ends occurs in one presentation if the twisted middle term is acyclic in degree one -/
theorem class_surjects {F : X.Modules ≌ X.Modules}
    (s : unitLine X ≅ F.functor.obj V)
    (a : Subsingleton (Cohomology (F.functor.obj D.E) 1)) :
    Function.Surjective (fun b : V ⟶ T => D.evaluate (F:=F) s b) := by
  intro x
  obtain ⟨y,w⟩ := cohomologyδ_surjective (D.short.map_of_exact F.functor) 0 1 rfl a x
  obtain ⟨b,rfl⟩ := (EPI.ExtRow.read_bijective (F:=F) (M:=T) (B:=V) s).2 y
  exact ⟨b,w⟩

theorem presentation_surjects
    (a : Subsingleton (Cohomology (E.E ⊗ M.dual.obj) 1)) :
    Function.Surjective (fun b : M.obj ⟶ T => LineExtension.value M (E.along b)) := by
  intro x
  let F := M.tensorRightDualEquivalence
  let e := cohomologyAddEquivOfIso (unitor M) 1
  let s := trivialization M
  obtain ⟨b,w⟩ := class_surjects (F:=F) (V:=M.obj) E s a (e.symm x)
  refine ⟨b,?_⟩
  change e ((E.along b).boundary (F:=F) s) = x
  refine (congrArg e (EPI.ExtRow.boundary_along (F:=F) s E b)).trans ?_
  exact (congrArg e w).trans (e.apply_symm_apply x)

theorem presentation_of_row
    (a : Subsingleton (Cohomology (E.E ⊗ M.dual.obj) 1)) :
    ∃ b : M.obj ⟶ T, R.Same (E.along b) := by
  obtain ⟨b,k⟩ := presentation_surjects (M:=M) E a (LineExtension.value M R)
  exact ⟨b,(LineExtension.same_iff M R _).mpr k.symm⟩
end

section
/-! The class representative section is affine-linear along the actual sheaf pencil -/
theorem affine_read (t : K) :
    EPI.ExtRow.read (F:=M.tensorRightDualEquivalence) (trivialization M) (slide v u t) =
      EPI.ExtRow.read (F:=M.tensorRightDualEquivalence) (trivialization M) u +
        t • EPI.ExtRow.read (F:=M.tensorRightDualEquivalence) (trivialization M) v := by
  let F := M.tensorRightDualEquivalence
  let _ : F.functor.Additive := F.functor.additive_of_preserves_binary_products
  let s := trivialization M
  have d (a b : M.obj ⟶ T) : EPI.ExtRow.read (F:=F) s (a+b) =
      EPI.ExtRow.read (F:=F) s a + EPI.ExtRow.read (F:=F) s b := by
    change (cohomologyFunctor X 0).map (F.functor.map (a+b)) (EPI.ExtRow.generator (F:=F) s) = _
    rw [Functor.map_add,Functor.map_add]
    rfl
  refine (d u (v ≫ T.globalSectionsSmul (baseRingToGlobalSections K X t))).trans ?_
  have z := EPI.ExtRow.read_comp (F:=F) s v (T.globalSectionsSmul (baseRingToGlobalSections K X t))
  have a : F.functor.map (T.globalSectionsSmul (baseRingToGlobalSections K X t)) =
      (F.functor.obj T).globalSectionsSmul (baseRingToGlobalSections K X t) :=
    scalar_right M.dual _ _
  rw [a,cohomologyMap_globalSectionsSmul_apply] at z
  exact congrArg (fun y => EPI.ExtRow.read (F:=F) s u + y) z
end

section
/-! A line of pole homomorphisms maps to an actual affine line in the original extension space -/
theorem affine_evaluation (t : K) :
    let F := M.tensorRightDualEquivalence
    let s := trivialization M
    D.evaluate (F:=F) s (slide v u t) =
      D.evaluate (F:=F) s u + t • D.evaluate (F:=F) s v := by
  intro F s
  let f := cohomologyδBaseLinear K X (D.short.map_of_exact F.functor) 0 1 rfl
  let z := fun b : M.obj ⟶ T => EPI.ExtRow.read (F:=F) s b
  have k : z (slide v u t) = z u + t • z v := affine_read (M:=M) u v t
  change f (z (slide v u t)) = f (z u) + t • f (z v)
  rw [k,map_add,f.map_smul]

/-- Class in the dual line's first cohomology, with the base-field scalar action. -/
abbrev poleRowClass (M : InvertibleSheaf X) (R : LineExtension.Rows M) :
    Cohomology M.dual.obj 1 := LineExtension.value M R

theorem value_slide (t : K) :
    poleRowClass M (E.along (slide v u t)) =
      poleRowClass M (E.along u) + t • poleRowClass M (E.along v) := by
  let f := cohomologyBaseLinearEquivOfIso K (unitor M) 1
  let F := M.tensorRightDualEquivalence
  let s := trivialization M
  have h (b : M.obj ⟶ T) : poleRowClass M (E.along b) =
      f (E.evaluate (F:=F) s b) := congrArg f (EPI.ExtRow.boundary_along (F:=F) s E b)
  rw [h,h,h,affine_evaluation (M:=M) E u v t,map_add,f.map_smul]
  rfl
end

section
/-! The canonical inclusion defines a pole presentation for any effective Cartier divisor -/
def poleRow (P : J.IsEffectiveCartier) :
    EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) (cokernel (canonicalPole P)) where
  E := (withPole P).obj
  i := canonicalPole P
  p := cokernel.π _
  w := cokernel.condition _
  short := by
    have m : Mono (includeIdeal (withPole P).obj J) := Lift.mono_include (withPole P) J
    have h : Mono (canonicalPole P) := by unfold canonicalPole; infer_instance
    refine ShortComplex.ShortExact.mk' ?_ h (inferInstanceAs (Epi (cokernel.π (canonicalPole P))))
    exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
end

section
/-! One divisor supported at a single rational point presents all degree-nine extensions -/
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)

theorem high_pole (hr : r ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    ∃ H : (r.ker ^ 12).IsEffectiveCartier,
      Subsingleton (Cohomology ((poleRow H).E ⊗ M.dual.obj) 1) := by
  obtain ⟨P,t⟩ := point_power_degree r hr 12
  refine ⟨P,?_⟩
  let _ := TauCeti.geometricallyConnected_of_section hr
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  obtain ⟨m,k⟩ := g
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  change finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2 at k
  let L := (withPole P).tensorProduct M.dual
  have h : L.eulerDegree K = 3 := by
    unfold L withPole
    rw [InvertibleSheaf.eulerDegree_tensorProduct,InvertibleSheaf.eulerDegree_dual,
      InvertibleSheaf.eulerDegree_dual,t,d]
    decide
  have y : 2 * (finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree K := by rw [k,h]; decide
  exact (Scheme.Modules.subsingleton_cohomology_congr
    ((withPole P).tensorProductObjIso M.dual) 1).mp
    (InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree L y)
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
