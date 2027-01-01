import EPIPaperICommonSymmetricAffinePolynomialCover
import EPIPaperICommonSymmetricAffineKernel
import EPIPaperICommonSymmetricAllClassLines

/-! Zariski persistence of the moving zero in arbitrary finite families of extension directions -/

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

section
/-! The affine family based at an arbitrary coefficient tuple -/
open AffineParameters
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)

def translated (N : Finset σ) (t : σ → K) : V ⟶ T :=
  b + ∑ i ∈ N, v i ≫ T.globalSectionsSmul (baseRingToGlobalSections K X (t i - a i))

theorem translated_at (N : Finset σ) : translated b v a N a = b := by
  simp only [translated,sub_self,map_zero,globalSectionsSmul_zero,Limits.comp_zero,
    Finset.sum_const_zero,add_zero]

theorem translated_insert [DecidableEq σ] (i : σ) (N : Finset σ) (h : i ∉ N) (t : σ → K) :
    translated b v a (Insert.insert i N) t = slide (v i) (translated b v a N t) (t i - a i) := by
  rw [translated,Finset.sum_insert h,slide,translated,add_comm (_ ≫ _),add_assoc]
end

section
/-! Every entry of the matching operator is an affine polynomial in all parameters -/
open AffineParameters
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
variable (K J)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]

include P in
theorem matching_family (N : Finset σ) :
    AffineParameters.family (fun t => matchEquations K J I D (translated b v a N t)) := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    intro x l
    simp only [translated,Finset.sum_empty,add_zero]
    exact scalar.const _
  | @insert i N e ih =>
    intro x l
    simp only [translated_insert b v a i N e,vary_matching K J P I D,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,l.map_smul,smul_eq_mul]
    exact (ih x l).add (scalar.variable_shift i _ _)
end

section
/-! The two matching tests on a common Zariski neighbourhood in pole coordinates -/
open AffineParameters
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
variable (K J)
variable [I.subscheme.Over (Spec (.of K))] [I.subschemeι.IsOver (Spec (.of K))]

variable [J.subscheme.Over (Spec (.of K))] [J.subschemeι.IsOver (Spec (.of K))]

include P in
theorem around_pairs [IsProper (X ↘ Spec (.of K))]
    [i : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (D.E ⊗ J.sheaf)]
    [j : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (V ⊗ J.sheaf)]
    (N : Finset σ) (d : MatchingIndex K J I D V)
    (s : separatedJets D b I J) (h : coveredPair D b I J) :
    ∀ᶠ t in around a, separatedJets D (translated b v a N t) I J ∧
      coveredPair D (translated b v a N t) I J := by
  let _ := d.domain
  let _ := d.target
  let _ := d.observation
  obtain ⟨y,z,g⟩ := (covered_iff K J I D b).mp h
  have q := AffineParameters.observed (X:=X) ⟨_,i⟩ ⟨_,j⟩ a _ (matching_family K J P I D b v a N)
    (readBoth K J D.E V) (LinearMap.fst K _ _) (LinearMap.snd K _ _) d.size
    (by rw [translated_at]; exact (separated_iff K J I D b).mp s)
    y (by rw [translated_at]; exact z) g
  filter_upwards [q] with t w
  rw [separated_iff K J I D,covered_iff K J I D]
  exact w
end

section
/-! The pole family induces the prescribed affine family of extension classes -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u : M.obj ⟶ T)
open AffineParameters
variable {σ : Type} (v : σ → (M.obj ⟶ T)) (a : σ → K)


theorem translated_value (N : Finset σ) (t : σ → K) :
    poleRowClass M (E.along (translated u v a N t)) =
      poleRowClass M (E.along u) + ∑ i ∈ N, (t i - a i) • poleRowClass M (E.along (v i)) := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    simp only [translated,Finset.sum_empty,add_zero]
  | @insert i N h ih =>
    rw [translated_insert u v a i N h, value_slide (M:=M) E _ (v i) (t i - a i), ih,
      Finset.sum_insert h, add_comm ((t i - a i) • _), add_assoc]
end

section
/-! The moving zero on a Zariski neighbourhood of an arbitrary good presentation -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u : M.obj ⟶ T)
open AffineParameters
variable {σ : Type} (v : σ → (M.obj ⟶ T)) (a : σ → K)

open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem near_presentation [Infinite K] [hl : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.E]
    (N : Finset σ)
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (s : separatedJets E u (p.ker^3) o.ker) (z : coveredPair E u (p.ker^3) o.ker) :
    ∀ᶠ t in around a, MovingAt K (p.ker^3) o.ker (E.along (translated u v a N t)).p := by
  let I := p.ker^3
  let J := o.ker
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have r := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (E.E ⊗ J.sheaf) :=
    (lineOnTwist ⟨E.E,hl⟩ r).property
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M.obj ⊗ J.sheaf) :=
    (lineOnTwist M r).property
  have q := around_pairs K J r I E u v a N (matching_index (M:=M) o p E h hp g d) s z
  filter_upwards [q] with t w
  exact moving_of_pair (M:=M) o p E _ h hp g d w.1 w.2
end

section
/-! Openness around any good class along arbitrary finite families of extension directions -/
open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u : M.obj ⟶ T)
open AffineParameters
variable {σ : Type} (v : σ → (M.obj ⟶ T)) (a : σ → K)

open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

theorem movingClass.near [IsAlgClosed K] [Infinite K]
    (N : Finset σ) (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    {x : Cohomology M.dual.obj 1} (c : movingClass K M (p.ker^3) o.ker x)
    (y : σ → Cohomology M.dual.obj 1) :
    ∀ᶠ t in around a, movingClass K M (p.ker^3) o.ker
      (x + ∑ i ∈ N, (t i - a i) • y i) := by
  obtain ⟨S,rfl,k⟩ := c
  obtain ⟨r,H,b,w,l,j,z⟩ :=
    centre_at_pole (M:=M) S _ o h g d k.ranks k.nonempty
  have e (i : σ) : ∃ f : M.obj ⟶ cokernel (canonicalPole H),
      poleRowClass M ((poleRow H).along f) = y i :=
    presentation_surjects (M:=M) (poleRow H) w (y i)
  choose v hv using e
  have n : poleRowClass M S = poleRowClass M ((poleRow H).along b) := (same_iff M _ _).mp l
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (poleRow H).E :=
    (withPole H).property
  filter_upwards [near_presentation (M:=M) o (poleRow H) b v a p N h hp g d j z] with t q
  refine ⟨_,?_,q⟩
  exact (translated_value (M:=M) (poleRow H) b v a N t).trans
    (congrArg₂ (· + ·) n.symm (Finset.sum_congr rfl fun i _ =>
      congrArg (fun m : Cohomology M.dual.obj 1 => (t i - a i) • m) (hv i)))
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
