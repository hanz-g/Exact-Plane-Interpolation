import EPIPaperICommonFastModelMarkedTrace
import EPIPaperIActualNativeSmoothAffineOffUnionMark
import EPIPaperICommonLineCoverHorizontalPoint

/-! I, §7.1. Obtain a smooth affine neighbourhood of a section from an ambient union and a single component of it. -/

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

section
/-! I, §7.1. Isolate a component of a finite schematic union at a point away from the other components. -/
variable {X : Scheme.{u}} {I J : X.IdealSheafData} {x : X}

theorem avoids_inf (h : x ∉ I.support) (k : x ∉ J.support) : x ∉ (I ⊓ J).support := by
  intro t
  have a : x ∈ (I * J).support := support_antitone
    (Scheme.IdealSheafData.le_def.mpr fun _ => Ideal.mul_le_inf) t
  exact Or.elim a h k

theorem avoids_all {ι : Type} [Fintype ι] (T : ι → X.IdealSheafData)
    (h : ∀ i, x ∉ (T i).support) : x ∉ (⨅ i, T i).support := by
  have a (s : Finset ι) : x ∉ (s.inf T).support := by
    classical
    induction s using Finset.induction_on with
    | empty => simp; exact fun y => y
    | @insert i s hi ih =>
      rw [Finset.inf_insert]
      exact avoids_inf (h i) ih
  simpa only [Finset.inf_eq_iInf,Finset.mem_univ,iInf_pos] using a Finset.univ

theorem isolate {ι : Type} [Fintype ι] (T : ι → X.IdealSheafData)
    (i : ι) (e : I = (⨅ j, T j) ⊓ J)
    (h : ∀ j, j ≠ i → x ∉ (T j).support) (k : x ∉ J.support) :
    ∃ R : X.IdealSheafData, I = T i ⊓ R ∧ x ∉ R.support := by
  classical
  refine ⟨(⨅ j : {j // j ≠ i}, T j) ⊓ J,?_,avoids_inf
    (avoids_all _ (fun j => h j j.property)) k⟩
  rw [e,← inf_assoc]
  congr 1
  exact le_antisymm (le_inf (iInf_le T i) (le_iInf fun j => iInf_le T j))
    (le_iInf fun j => by
      by_cases t : j = i
      · rw [t]
        exact inf_le_left
      exact inf_le_right.trans (iInf_le (fun j : {j // j ≠ i} => T j) ⟨j,t⟩))
end

section
/-! I, §7.1. An embedded component in an ambient schematic union gives a component and residual ideal in the fibre. -/
variable {X Y Z : Scheme.{u}} {R : X.IdealSheafData}

theorem into_fibre (b : Y ⟶ X) [IsClosedImmersion b]
    (l : Z ⟶ X) [IsClosedImmersion l] (e : b.ker = l.ker ⊓ R) :
    ∃ (I : Y.IdealSheafData) (f : Z ≅ I.subscheme),
      I ⊓ R.comap b = ⊥ ∧ f.hom ≫ I.subschemeι ≫ b = l := by
  let v := IsClosedImmersion.lift b l (e.trans_le inf_le_left)
  have r : v ≫ b = l := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (v ≫ b) := r.symm ▸ (inferInstance : IsClosedImmersion l)
  have : IsClosedImmersion v := IsClosedImmersion.of_comp v b
  let I := v.ker
  have k : I.subschemeι.ker = v.ker := I.ker_subschemeι
  let g := IsClosedImmersion.lift I.subschemeι v k.le
  have : IsIso g := IsClosedImmersion.isIso_lift _ _ k
  refine ⟨I,asIso g,?_,?_⟩
  · have a : (I ⊓ R.comap b).map b = (⊥ : Y.IdealSheafData).map b := by
      rw [Scheme.IdealSheafData.map_inf,map_comap_of_isClosedImmersion,
        sup_eq_left.mpr (e.trans_le inf_le_right),Scheme.IdealSheafData.map_bot]
      exact (congrArg (· ⊓ R) ((Scheme.IdealSheafData.map_ker v b).trans
        (congrArg (fun w => w.ker) r))).trans e.symm
    simpa only [comap_map_of_isClosedImmersion_comp] using
      congrArg (fun J => J.comap b) a
  change g ≫ _ ≫ b = l
  rw [← Category.assoc,show g ≫ I.subschemeι = v from IsClosedImmersion.lift_fac _ _ _,r]
end

section
/-! I, §7.1. A section through an isolated line component has a smooth affine relative neighbourhood. -/
open ProjCoordinates (space ground)
open EPI.NativeSmoothTraitHorizontalSection IsLocalRing
open EPI.FastChain.LineCover (origin origin_closed)
variable {X Y Z : Scheme.{u}} {R : X.IdealSheafData}
    {π : Z ⟶ Spec (.of (PowerSeries K))} {a : Y ⟶ Z} {p : Y ⟶ Spec (.of K)}
    {σ : Spec (.of (PowerSeries K)) ⟶ Z}

theorem chart [CharZero K] [Flat π] [LocallyOfFiniteType π]
    [TauCeti.AlgebraicGeometry.IsRegular Z] (sq : IsPullback a p π (origin K))
    (i : Z ⟶ X) [IsClosedImmersion i]
    (l : space K 1 ⟶ X) [IsClosedImmersion l] (e : (a ≫ i).ker = l.ker ⊓ R)
    (d : X ⟶ Spec (.of (PowerSeries K))) (h : l ≫ d ≫ CurveEuler.fieldMap K = ground K 1)
    (k : p = a ≫ i ≫ d ≫ CurveEuler.fieldMap K)
    (w : Spec (.of K) ⟶ space K 1)
    (atMark : w ≫ l = origin K ≫ σ ≫ i)
    (off : (w ≫ l) (closedPoint K) ∉ R.support) :
    ∃ U : Z.affineOpens, ⊤ ≤ σ ⁻¹ᵁ U.val ∧ SmoothOfRelativeDimension 1 (U.val.ι ≫ π) ∧
      a ⁻¹ᵁ U.val ≤ (R.comap (a ≫ i)).support.compl := by
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion a := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨I,f,hf,r⟩ := into_fibre (a ≫ i) l e
  have s : f.hom ≫ I.subschemeι ≫ p = ground K 1 := by
    rw [k,← Category.assoc a,← Category.assoc I.subschemeι,← Category.assoc,r,h]
  have y : I.subschemeι ((w ≫ f.hom) (closedPoint K)) ∈ (R.comap (a ≫ i)).support.compl := by
    rw [support_comap]
    change ((w ≫ f.hom) ≫ I.subschemeι ≫ a ≫ i) (closedPoint K) ∉ R.support
    rwa [Category.assoc,r]
  obtain ⟨U,t,z,u⟩ := actual_native_smooth_affine_near_off_union_mark K π a p sq I _
    hf f.symm s (w ≫ f.hom) y (Thickness.laurent_smooth π)
  refine ⟨U,?_,z,u⟩
  have g : (w ≫ f.hom) ≫ I.subschemeι ≫ a = origin K ≫ σ := by
    rw [← cancel_mono i]
    simp only [Category.assoc,r,atMark]
  change ((w ≫ f.hom) ≫ I.subschemeι ≫ a) (closedPoint K) ∈ U.val at t
  rw [g] at t
  change σ (origin K (closedPoint K)) ∈ U.val at t
  rw [origin_closed] at t
  exact (Scheme.preimage_eq_top_of_closedPoint_mem σ t).ge
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
