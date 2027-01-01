import EPIPaperICommonSymmetricMarkedFibre
import EPIPaperICommonSymmetricChoosePoleCentre

/-! A common pole presentation with arbitrary kernel line and a regular marked centre -/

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
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)
variable {L : X.Modules} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open Hartogs Filter
attribute [local instance] openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open TauCeti.AlgebraicGeometry
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable (I : X.IdealSheafData)
open Module
attribute [local instance] Presented.split_qc Presented.pull_qc
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}

section
/-! One affine pole presentation for all extensions with arbitrary kernel -/
namespace Presented

theorem presentation (R : EPI.ExtRow A N.obj)
    (a : Subsingleton (Cohomology (D.E ⊗ N.dual.obj) 1)) :
    ∃ b : N.obj ⟶ T, R.Same (D.along b) := by
  let F := N.tensorRightDualEquivalence
  let s := trivialization N
  obtain ⟨b,h⟩ := class_surjects (F:=F) (V:=N.obj) D s a (R.boundary (F:=F) s)
  exact ⟨b,(EPI.ExtRow.same_iff (F:=F) s R _).mpr
    (h.symm.trans (EPI.ExtRow.boundary_along (F:=F) s D b).symm)⟩

def polar (B : InvertibleSheaf X) (H : J.IsEffectiveCartier) :
    B.obj ⟶ (withPole H).obj ⊗ B.obj :=
  (λ_ B.obj).inv ≫ canonicalPole H ▷ B.obj

def pole (B : InvertibleSheaf X) (H : J.IsEffectiveCartier) :
    EPI.ExtRow B.obj (cokernel (polar B H)) where
  E := (withPole H).obj ⊗ B.obj
  i := polar B H
  p := cokernel.π _
  w := cokernel.condition _
  short := by
    have m : Mono (canonicalPole H) := (poleRow H).short.mono_f
    have : (tensorRight B.obj).IsEquivalence := by
      rw [← B.tensorRightDualEquivalence_inverse]
      infer_instance
    have n := (tensorRight B.obj).map_mono (canonicalPole H)
    have h : Mono (polar B H) := mono_comp _ ((tensorRight B.obj).map (canonicalPole H))
    refine ShortComplex.ShortExact.mk' ?_ h (inferInstanceAs (Epi (cokernel.π (polar B H))))
    exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
end Presented
end

section
/-! An explicit positive pole order for a pair of arbitrary line bundles -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)

theorem polar_exists (hr : r ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (B N : InvertibleSheaf X) :
    ∃ (n : ℕ) (H : (r.ker ^ n).IsEffectiveCartier), n ≠ 0 ∧
      Subsingleton (Cohomology ((pole B H).E ⊗ N.dual.obj) 1) := by
  let n := (2 + N.eulerDegree K - B.eulerDegree K).toNat + 1
  obtain ⟨P,t⟩ := point_power_degree r hr n
  refine ⟨n,P,Nat.succ_ne_zero _,?_⟩
  let _ := TauCeti.geometricallyConnected_of_section hr
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  obtain ⟨m,k⟩ := g
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  change finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2 at k
  let L := ((withPole P).tensorProduct B).tensorProduct N.dual
  have y : 2 * (finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree K := by
    unfold L withPole
    rw [InvertibleSheaf.eulerDegree_tensorProduct,InvertibleSheaf.eulerDegree_tensorProduct,
      InvertibleSheaf.eulerDegree_dual,InvertibleSheaf.eulerDegree_dual,t,k]
    unfold n
    omega
  let e := ((withPole P).tensorProduct B).tensorProductObjIso N.dual ≪≫
    whiskerRightIso ((withPole P).tensorProductObjIso B) N.dual.obj
  exact (Scheme.Modules.subsingleton_cohomology_congr e 1).mp
    (InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree L y)
end Presented
end

section
/-! Fibrewise detection outside a single high pole -/
namespace Presented

variable [IsSeparated (X ↘ Spec (.of K))]

theorem polar_off {Y : Scheme.{u}} (g : Y ⟶ X) (r : Spec (.of K) ⟶ X) (hr : r ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    {n : ℕ} (hn : n ≠ 0) (H : (r.ker ^ n).IsEffectiveCartier)
    (v : ∀ y : Y, g y ≠ r (closedPoint K)) :
    IsIso ((Scheme.Modules.pullback g).map (pole B H).i) := by
  change IsIso ((Scheme.Modules.pullback g).map (polar B H))
  unfold polar
  rw [Functor.map_comp,Functor.Monoidal.map_whiskerRight]
  suffices IsIso ((Scheme.Modules.pullback g).map (canonicalPole H)) by infer_instance
  apply invertible_away H g
  apply (comap_eq_top_iff _ _).mpr
  apply top_unique
  intro y _ c
  have t : g y ∈ ((r.ker ^ n).support : Set X) := c
  let _ : IsClosedImmersion r := r.isClosedImmersion_of_comp_eq_id hr
  rw [support_pow _ n hn,Scheme.Hom.support_ker,
    r.isClosedEmbedding.isClosed_range.closure_eq] at t
  obtain ⟨x,w⟩ := t
  exact v y (w.symm.trans (congrArg r (Subsingleton.elim _ _)))
end Presented
end

section
/-! A rational point outside the vanishing locus of the projected section -/
namespace Presented

open EPI.NativeCurveFinitePointAvoidance
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (R : EPI.ExtRow B.obj N.obj)

theorem choose_polar [IsAlgClosed K] (d : B.eulerDegree K < 0)
    (s : Γ(R.E,⊤)) (z : zeroFree R.E s) (o : Spec (.of K) ⟶ X) :
    ∃ r : Spec (.of K) ⟶ X, r ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      let g := X.fromSpecResidueField (r (closedPoint K))
      g.pullbackSectionsLE N.obj ⊤ ⊤ g.preimage_top.ge (R.p.app ⊤ s) ≠ 0 := by
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have t : R.p.app ⊤ s ≠ 0 := by
    intro v
    have h := R.short.exact.map_of_mono_of_preservesKernel (sectionsFunctor (⊤ : X.Opens))
      R.short.mono_f inferInstance
    obtain ⟨x,w⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h s).mp v
    have a : x = 0 := by
      by_contra n
      exact (not_le_of_gt d) (B.eulerDegree_nonneg_of_ne_zero K _ n)
    have e := w.symm.trans ((congrArg (R.i.app ⊤) a).trans (map_zero _))
    apply z (o (closedPoint K))
    rw [e,map_zero]
  let : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have u : N.obj.nonvanishingLocus (R.p.app ⊤ s) ≠ ⊥ :=
    fun e => t ((nonvanishingLocus_eq_bot_iff _).mp e)
  obtain ⟨r,k,y,_⟩ := actual_native_curve_rational_point_avoid_finite K _ u ∅ (by simp)
  exact ⟨r,k,(mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top _)).mp y⟩
end Presented
end

section
/-! Invariance of the dimension of the projected kernel under a commuting isomorphism -/
namespace Presented

variable (f : W ⟶ V) (q : A ⟶ V) (e : W ≅ A)

theorem marked_move (w : e.hom ≫ q = f) (s : Γ(W,⊤)) :
    e.hom.app ⊤ s ∈ markedKernel K I q ↔ s ∈ markedKernel K I f := by
  subst f
  rw [marked_mem,marked_mem]
  unfold projectedZero
  rw [Scheme.Hom.pullbackSectionsLE_naturality,Scheme.Hom.pullbackSectionsLE_naturality]
  rfl

theorem marked_rank (w : e.hom ≫ q = f) :
    finrank K (markedKernel K I f) = finrank K (markedKernel K I q) := by
  let H : markedKernel K I f →ₗ[K] markedKernel K I q :=
    (linear K e.hom).restrict (fun s m => (marked_move K I f q e w s).mpr m)
  have t := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))
  have j : Function.Bijective H := by
    constructor
    · intro s y v
      exact Subtype.ext (t.injective (congrArg Subtype.val v))
    · intro y
      obtain ⟨s,r⟩ := t.surjective y.val
      exact ⟨⟨s,(marked_move K I f q e w s).mp (r.symm ▸ y.property)⟩,Subtype.ext r⟩
  exact (LinearEquiv.ofBijective H j).finrank_eq

theorem free_move (s : Γ(W,⊤)) (a : zeroFree W s) :
    zeroFree A (e.hom.app ⊤ s) := by
  intro x m
  let g := X.fromSpecResidueField x
  apply a x
  rw [← g.pullbackSectionsLE_top] at m ⊢
  have h := zero_under_map g e.inv _ m
  rw [← ConcreteCategory.comp_apply,← Hom.comp_app,e.hom_inv_id] at h
  exact h
end Presented
end

section
/-! A common presentation of two extensions retaining a regular marked centre -/
namespace Presented

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (R : EPI.ExtRow B.obj N.obj)

theorem polar_pair [IsAlgClosed K] (o : Spec (.of K) ⟶ X)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : B.eulerDegree K < 0)
    (s : Γ(R.E,⊤)) (z : zeroFree R.E s) (m : projectedZero I R.p s)
    (l : finrank K (markedKernel K I R.p) = 4) (S : EPI.ExtRow B.obj N.obj) :
    ∃ (r : Spec (.of K) ⟶ X) (n : ℕ) (H : (r.ker ^ n).IsEffectiveCartier)
      (x y : N.obj ⟶ cokernel (polar B H)), let D₀ := pole B H
      R.Same (D₀.along x) ∧ S.Same (D₀.along y) ∧
      finrank K (markedKernel K I (D₀.along x).p) = 4 ∧ centre D₀ x I := by
  obtain ⟨r,h,t⟩ := choose_polar (B:=B) (N:=N) K R d s z o
  obtain ⟨n,H,hn,u⟩ := polar_exists K r h g B N
  let D₀ := pole B H
  obtain ⟨x,k⟩ := presentation (N:=N) D₀ R u
  obtain ⟨y,c⟩ := presentation (N:=N) D₀ S u
  refine ⟨r,n,H,x,y,k,c,?_⟩
  obtain ⟨e,_,w⟩ := k
  refine ⟨(marked_rank K I R.p _ e w).symm.trans l,
    centre_of_section D₀ x I (e.hom.app ⊤ s) ?_ (free_move e s z) ?_⟩
  · rw [← marked_mem (K:=K),marked_move K I R.p _ e w,marked_mem]
    exact m
  intro a
  by_cases f : a = r (closedPoint K)
  · subst a
    right
    have j : (D₀.along x).p.app ⊤ (e.hom.app ⊤ s) = R.p.app ⊤ s :=
      congrArg (fun b : R.E ⟶ N.obj => b.app ⊤ s) w
    rw [j]
    exact t
  left
  exact polar_off (B:=B) K _ r h hn H fun i => by rwa [X.fromSpecResidueField_apply]
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
