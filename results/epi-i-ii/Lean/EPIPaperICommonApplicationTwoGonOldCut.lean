import EPIPaperICommonApplicationTwoNodeCut
import EPIPaperIScalarDegreeZeroCut
import EPIPaperISectionCurveTest

/-! Multidegree (1,0) on a schematic two-gon. The primitive cut is one rational point of the old component, away from the two labelled ends. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}
variable {W : Scheme.{u}} {l : X ⟶ Y} {w : W ⟶ Y}
    [IsClosedImmersion l] [IsClosedImmersion w]
open TauCeti.AlgebraicGeometry BinaryFrame Branch
open Copies (SpecOf)
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [W.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [IsProper (W ↘ Spec (.of K))]
    [IsIntegral X] [IsIntegral W]
    [RelativeDimensionLE 1 (X ↘ Spec (.of K))] [RelativeDimensionLE 1 (W ↘ Spec (.of K))]
    {u : Y ⟶ Spec (.of K)} {i : Y ⟶ B} [Mono i]
    {a : X ⟶ B} {b : W ⟶ B}
    {p : Bool → (SpecOf K ⟶ X)} {r : Bool → (SpecOf K ⟶ W)} (m : SpecOf K)
    {M : InvertibleSheaf B} {z : Γ(M.obj,⊤)}
local notation "I" => M.zeroIdealSheaf z
local notation "J" => Scheme.IdealSheafData.comap (M.zeroIdealSheaf z) i

theorem old_cut (oa : l ≫ i = a) (bb : w ≫ i = b) (base : l ≫ u = X ↘ Spec (.of K))
    (cov : l.ker ⊓ w.ker = ⊥)
    (labels : ∀ d, p d ≫ a = r d ≫ b) (ne : p false m ≠ p true m)
    (da : ((InvertibleSheaf.pullback a).obj M).eulerDegree K = 1)
    (db : ((InvertibleSheaf.pullback b).obj M).eulerDegree K = 0)
    (nz : i.pullbackSections M.obj ⊤ z ≠ 0) :
    IsIso ((J).subschemeι ≫ u) ∧ (I).comap b = ⊤ ∧
      (∀ d, ((I).comap a).comap (p d) = ⊤) ∧
      Nonempty (RationalSection K ((I).comap a)) := by
  have n : J ≠ ⊥ := fun k => nz ((SectionCurve.zero_test M z i).mp k)
  have t (d : Bool) : p d ≫ l = r d ≫ w := by
    apply (cancel_mono i).mp
    rw [Category.assoc,Category.assoc,oa,bb,labels]
  have h : (J).comap l = (I).comap a := by rw [← comap_comp,oa]
  have k : (J).comap w = (I).comap b := by rw [← comap_comp,bb]
  have L : (J).comap l ≠ ⊥ → Nonempty (RationalSection K ((J).comap l)) := by
    rw [h,← M.zeroIdealSheaf_pullbackSections]
    intro y
    obtain ⟨j,_⟩ := degree_one_point da
      (fun e => y ((InvertibleSheaf.zeroIdealSheaf_eq_bot_iff _ _).mpr e))
    exact ⟨j⟩
  have c : (J).comap w = ⊥ ∨ (J).comap w = ⊤ := by
    rw [k,← M.zeroIdealSheaf_pullbackSections]
    exact degree_zero_cut db _
  obtain ⟨q,v,o⟩ := two_node_cut (v:=X ↘ Spec (.of K)) m
    (Subsingleton.elim (α:=PrimeSpectrum K) _ _) ne t cov n
    (fun e => rational_cut_iso (L e).some) c
  have f := L q
  have y := cut_from_old cov v base (rational_cut_iso f.some)
  rw [h] at f o
  exact ⟨y,k.symm.trans v,o,f⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
