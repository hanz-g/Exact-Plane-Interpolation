import EPIPaperISexticOriginalCobleDVRGenericProjectiveMarks
import EPIPaperISexticOriginalCobleDVRGenericMarkedSeparatorAlgebra

/-! The ten original generic closed marked sections are pairwise disjoint
on the literal fraction-field projective plane. Their intersection
ideal is the product, including every common power. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData EPIOneMarkedRees
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev A := MvPolynomial (Fin 2) (L K)
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev p := originalCobleDVRGenericMarks K v
private abbrev a := originalCobleDVRGenericPlaneParameterization K
private abbrev m (i : Fin 10) := originalCobleDVRGenericProjectiveMark K v i
private abbrev J (i : Fin 10) := (m K v i).ker

theorem originalCobleDVRGenericProjectiveMark_isClosedImmersion (i : Fin 10) :
    IsClosedImmersion (m K v i) :=
  MorphismProperty.of_isPullback (originalCobleDVRGenericProjectiveMark_cartesian K v i).flip
    (originalCobleDVRProjectiveMark_isClosedImmersion K v i)

theorem originalCobleDVRGenericProjectiveMark_support (i : Fin 10) :
    ((J K v i).support : Set (P K)) = Set.range (m K v i) := by
  let _ : IsClosedImmersion (m K v i) := originalCobleDVRGenericProjectiveMark_isClosedImmersion K v i
  change ((m K v i).ker.support : Set (P K)) = Set.range (m K v i)
  rw [Scheme.Hom.support_ker (m K v i),(m K v i).isClosedEmbedding.isClosed_range.closure_eq]

theorem originalCobleDVRGenericProjectiveMarks_pairwise_disjoint_support :
    Pairwise (fun i j : Fin 10 =>
      Disjoint ((J K v i).support : Set (P K)) ((J K v j).support : Set (P K))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rw [originalCobleDVRGenericProjectiveMark_support K v i] at hi
  rw [originalCobleDVRGenericProjectiveMark_support K v j] at hj
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  let fi := originalCobleDVRGenericMarkGraph K v i
  let fj := originalCobleDVRGenericMarkGraph K v j
  let _ : IsOpenImmersion (a K) := originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
  have hxy : fi x = fj y := (a K).injective (by
    exact (Scheme.Hom.comp_apply fi (a K) x).symm.trans
      (hx.trans (hy.symm.trans (Scheme.Hom.comp_apply fj (a K) y))))
  let s := originalCobleDVRGenericMarkedSeparator K v i
  have hmem : s∈(fj y).asIdeal := by
    change MvPolynomial.eval (markCoordinate (p K v j)) s∈y.asIdeal
    have e : MvPolynomial.eval (markCoordinate (p K v j)) s=0 :=
      EPI.MarkedCenter.eval_zero _ (originalCobleDVRGenericMarkedSeparator_other_mark K v i j hij.symm)
    exact e.symm ▸ y.asIdeal.zero_mem
  have hm : s∈(fi x).asIdeal :=
    (congrArg (fun z : Spec (CommRingCat.of (A K)) => s∈z.asIdeal) hxy).mpr hmem
  change MvPolynomial.eval (markCoordinate (p K v i)) s∈x.asIdeal at hm
  have hUnit : IsUnit (MvPolynomial.eval (markCoordinate (p K v i)) s) :=
    isUnit_iff_ne_zero.mpr (originalCobleDVRGenericMarkedSeparator_eval_ne K v i)
  exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hm hUnit)

private theorem generic_mark_ideal_sup (i j : Fin 10) (h : i≠j) :
    J K v i ⊔ J K v j = ⊤ := by
  apply (support_eq_bot_iff _).mp
  rw [support_sup]
  apply SetLike.coe_injective
  change (((J K v i).support : Set (P K)) ∩ ((J K v j).support : Set (P K)))=∅
  exact Set.disjoint_iff_inter_eq_empty.mp
    (originalCobleDVRGenericProjectiveMarks_pairwise_disjoint_support K v h)

theorem originalCobleDVRGenericProjectiveCenter_eq_product :
    originalCobleDVRGenericProjectiveCenter K v = ∏ i : Fin 10, J K v i := by
  classical
  change (⨅ i, J K v i)=∏ i, J K v i
  ext U : 2
  let e : (P K).IdealSheafData →* Ideal Γ(P K,U.val) :=
    { toFun I := I.ideal U
      map_one' :=
        (congrArg (fun I : (P K).IdealSheafData => I.ideal U)
          (Scheme.IdealSheafData.one_eq_top (X := P K))).trans
          ((congrFun (Scheme.IdealSheafData.ideal_top (X := P K)) U).trans
            (Ideal.one_eq_top).symm)
      map_mul' _ _ := rfl }
  have hcop : ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)).Pairwise
      (fun i j => IsCoprime ((J K v i).ideal U) ((J K v j).ideal U)) := by
    intro i _ j _ h
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have hU := congrArg (fun I : (P K).IdealSheafData => I.ideal U)
      (generic_mark_ideal_sup K v i j h)
    exact hU
  have hProd : (∏ i : Fin 10, (J K v i).ideal U) = ⨅ i, (J K v i).ideal U := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop)
  have hA : (⨅ i, J K v i).ideal U = ⨅ i, (J K v i).ideal U := by
    rw [ideal_iInf,iInf_apply]
  have hB : (∏ i : Fin 10, J K v i).ideal U = ∏ i : Fin 10, (J K v i).ideal U := by
    change e (∏ i : Fin 10, J K v i) = ∏ i : Fin 10, e (J K v i)
    exact map_prod e (J K v) Finset.univ
  exact hA.trans (hProd.symm.trans hB.symm)

theorem originalCobleDVRGenericProjectiveCenter_pow_eq_product (n : ℕ) :
    (originalCobleDVRGenericProjectiveCenter K v)^n =
      ∏ i : Fin 10, ((originalCobleDVRGenericProjectiveMark K v i).ker)^n := by
  rw [originalCobleDVRGenericProjectiveCenter_eq_product K v,← Finset.prod_pow]

theorem originalCobleDVRGenericProjectiveCenter_support_has_mark (z : P K)
    (hz : z∈(originalCobleDVRGenericProjectiveCenter K v).support) :
    ∃ i : Fin 10, z∈Set.range (m K v i) := by
  classical
  have hFin (s : Finset (Fin 10)) : z∈(∏ i ∈ s, J K v i).support →
      ∃ i∈s, z∈(J K v i).support := by
    induction s using Finset.induction_on with
    | empty =>
      intro h
      rw [Finset.prod_empty,one_eq_top,support_top] at h
      exact False.elim h
    | insert i s hi ih =>
      intro h
      rw [Finset.prod_insert hi,support_mul] at h
      rcases (show z∈(J K v i).support ∨ z∈(∏ j ∈ s,J K v j).support from h) with h | h
      · exact ⟨i,Finset.mem_insert_self i s,h⟩
      · obtain ⟨j,hj,hz⟩ := ih h
        exact ⟨j,Finset.mem_insert_of_mem hj,hz⟩
  rw [originalCobleDVRGenericProjectiveCenter_eq_product K v] at hz
  obtain ⟨i,_,hi⟩ := hFin Finset.univ hz
  exact ⟨i,(congrArg (fun V : Set (P K) => z∈V)
    (originalCobleDVRGenericProjectiveMark_support K v i)).mp hi⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
