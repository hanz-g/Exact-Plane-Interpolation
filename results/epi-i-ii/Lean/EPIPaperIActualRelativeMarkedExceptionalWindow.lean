import EPI.SeamRadialChartModel
import BiranIINativeGraphDistinctVariableRegular
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Localization.Ideal

/-! The original marked blowup window over an arbitrary coefficient ring:
its two actual displaced coordinate generators are weakly regular and
its centre quotient is exactly the same marked section over R. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open RingTheory.Sequence
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Marked hiding X
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem pair_map_flat {P A : Type u} [CommRing P] [CommRing A]
    (f : P →+* A) (hf : f.Flat) (a b : P)
    (h : IsWeaklyRegular P [a,b]) : IsWeaklyRegular A [f a,f b] := by
  let _ : Algebra P A := f.toAlgebra
  let _ : Module.Flat P A := RingHom.flat_algebraMap_iff.mp hf
  exact h.of_flat (S := A)

private theorem origin_pair (R : Type u) [CommRing R] :
    IsWeaklyRegular (Polys R)
      [(MvPolynomial.X (0 : Fin 2) : Polys R), MvPolynomial.X (1 : Fin 2)] := by
  let P := Polys R
  let a : P := MvPolynomial.X 0
  let b : P := MvPolynomial.X 1
  change IsWeaklyRegular P [a,b]
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  have ha : IsLeftRegular a :=
    (show IsRegular (MvPolynomial.X (0 : Fin 2) : Polys R) from MvPolynomial.isRegular_X).left
  refine ⟨isLeftRegular_iff.mp ha, ?_⟩
  change IsSMulRegular (QuotSMulTop a P) b
  unfold QuotSMulTop
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  have h : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b) :=
    BiranII.NativeGraphDistinctVariableRegular.actual_distinct_variable_quotient_regular
      (by decide : (0 : Fin 2) ≠ 1)
  intro x y hxy
  change Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b * x =
    Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b * y at hxy
  exact h hxy

variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (L : ProjectiveMarks.Window W j)

def relativeMarkedWindowPivot (i : Fin 2) : LocalRing L :=
  localMap L (delta (W j) i)

theorem actual_relative_marked_window_weakly_regular_pair :
    IsWeaklyRegular (LocalRing L)
      [relativeMarkedWindowPivot L 0,relativeMarkedWindowPivot L 1] := by
  let P := Polys R
  let A := LocalRing L
  let e : P ≃+* P := (RadialChart.shift (W j)).symm
  let g : P →+* A := localMap L
  let f : P →+* A := g.comp e.toRingHom
  have hg : g.Flat := by
    change (algebraMap P A).Flat
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A (Submonoid.powers L.mask))
  have hFlat : f.Flat := (RingHom.Flat.of_bijective e.bijective).comp hg
  have h (i : Fin 2) : f (MvPolynomial.X i) = relativeMarkedWindowPivot L i :=
    congrArg g (RadialChart.center_X (W j) i)
  have hp := pair_map_flat f hFlat
    (MvPolynomial.X 0) (MvPolynomial.X 1) (origin_pair R)
  rwa [h 0,h 1] at hp

theorem actual_relative_marked_window_pair_generates :
    Ideal.ofList [relativeMarkedWindowPivot L 0,relativeMarkedWindowPivot L 1] =
      radialIdeal L := by
  have hRange :
      Set.range (relativeMarkedWindowPivot L) =
        {relativeMarkedWindowPivot L 0, relativeMarkedWindowPivot L 1} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  have hSpan :
      Ideal.span (Set.range (relativeMarkedWindowPivot L)) = radialIdeal L := by
    rw [radialIdeal,generators,Ideal.map_span,← Set.range_comp]
    rfl
  have hList : {z : LocalRing L | z ∈
      [relativeMarkedWindowPivot L 0,relativeMarkedWindowPivot L 1]} =
      Set.range (relativeMarkedWindowPivot L) := by
    rw [hRange]
    ext z
    simp
  exact (congrArg Ideal.span hList).trans hSpan

def relativeMarkedWindowEval : LocalRing L →+* R :=
  IsLocalization.Away.lift (g := MvPolynomial.eval (W j)) L.mask
    (by rw [L.one]; exact isUnit_one)

theorem actual_relative_marked_window_eval_comp :
    (relativeMarkedWindowEval L).comp (localMap L) = MvPolynomial.eval (W j) :=
  IsLocalization.Away.lift_comp L.mask _

theorem actual_relative_marked_window_eval_coeff (x : Polys R) :
    relativeMarkedWindowEval L (localMap L x) = MvPolynomial.eval (W j) x :=
  RingHom.congr_fun (actual_relative_marked_window_eval_comp L) x

theorem actual_relative_marked_window_eval_surjective :
    Function.Surjective (relativeMarkedWindowEval L) := by
  intro r
  refine ⟨localMap L (C r),?_⟩
  rw [actual_relative_marked_window_eval_coeff,eval_C]

theorem actual_relative_marked_window_eval_kernel :
    (relativeMarkedWindowEval L).ker = radialIdeal L := by
  have h := RingHom.ker_eq_map_of_isLocalization (relativeMarkedWindowEval L)
    (Submonoid.powers L.mask) (actual_relative_marked_window_eval_comp L)
  exact h.trans (congrArg (Ideal.map (localMap L)) (generators_eq (W j)))

def relativeMarkedWindowQuotient :
    LocalRing L ⧸ radialIdeal L ≃+* R :=
  (Ideal.quotEquivOfEq (actual_relative_marked_window_eval_kernel L).symm).trans
    ((relativeMarkedWindowEval L).quotientKerEquivOfSurjective
      (actual_relative_marked_window_eval_surjective L))

theorem actual_relative_marked_window_quotient_mk (x : LocalRing L) :
    relativeMarkedWindowQuotient L (Ideal.Quotient.mk (radialIdeal L) x) =
      relativeMarkedWindowEval L x := by
  simp only [relativeMarkedWindowQuotient,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem actual_relative_marked_window_quotient_mark :
    Spec.map (CommRingCat.ofHom (relativeMarkedWindowQuotient L).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (radialIdeal L))) ≫ around L =
        markedPoint (W j) := by
  have hf : (relativeMarkedWindowQuotient L).toRingHom.comp
      (Ideal.Quotient.mk (radialIdeal L)) = relativeMarkedWindowEval L :=
    RingHom.ext (actual_relative_marked_window_quotient_mk L)
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hf,
    around,basic,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,
    actual_relative_marked_window_eval_comp,markedPoint,atMark]

end
end EPI.Incidence.Coble.RelativeExceptional
