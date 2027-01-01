import EPIPaperICommonCoordinateSwapAndTranslate

/-! I, §7.1. One projective coordinate for the mark, the finite branches and the reciprocal parameter at infinity. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. Complement of the fourth branch. -/
variable {q : Spec (.of K) ⟶ R}

theorem chart_range (e : R ≅ projectiveLine K)
    (d : q ≫ e.hom = polynomialPoint K (RingHom.id K) 0 0) (x : R) :
    x ∈ Set.range (polynomialChartι K 1 ≫ e.inv) ↔ x ≠ q (closedPoint K) := by
  apply change_target e _ _
  intro y
  have n : e.hom (q (closedPoint K)) ∉ Set.range (polynomialChartι K 1) := by
    change (q ≫ e.hom) (closedPoint K) ∉ _
    erw [d,polynomialPoint_mem_range_polynomialChartι_iff_of_ne K (RingHom.id K) (show (0 : Fin 2) ≠ 1 by decide) 0 (closedPoint K)]
    exact not_not_intro (zero_mem _)
  exact ⟨fun h t => n (t ▸ h),fun h => by
    by_contra a
    exact h ((opposite_zero a).trans (opposite_zero n).symm)⟩
end

section
/-! I, §7.1. One projective isomorphism puts the mark at zero and the last point at infinity. -/
variable {q : Spec (.of K) ⟶ R}

theorem marked_iso (e : R ≅ projectiveLine K)
    (b : e.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ)
    (v : p ≫ ρ = 𝟙 _) (w : q ≫ ρ = 𝟙 _) (n : p (closedPoint K) ≠ q (closedPoint K)) :
    ∃ u : R ≅ projectiveLine K,
      u.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ ∧
      q ≫ u.hom = polynomialPoint K (RingHom.id K) 0 0 ∧
      p ≫ u.hom = polynomialPoint K (RingHom.id K) 1 0 := by
  obtain ⟨k,g,t⟩ := move_last (t:=q ≫ e.hom) (by rw [Category.assoc,b,w])
  let l := e ≪≫ k
  have m : l.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ := by
    unfold l
    rw [Iso.trans_hom,Category.assoc,g,b]
  have a : q ≫ l.hom = polynomialPoint K (RingHom.id K) 0 0 :=
    (Category.assoc _ _ _).symm.trans t
  obtain ⟨r,u⟩ := read_point _ (show (polynomialChartι K 1 ≫ l.inv) ≫ ρ = base K by
    rw [Category.assoc,← m,Iso.inv_hom_id_assoc,polynomialChartι_over]) v
    ((chart_range l a _).mpr n)
  refine ⟨l ≪≫ translationBy K (-r),?_,?_,?_⟩
  · rw [Iso.trans_hom,Category.assoc,translationBy_hom_over,m]
  · rw [Iso.trans_hom,← Category.assoc,a,translation_fixed]
  rw [← u,Iso.trans_hom,Category.assoc,Category.assoc (polynomialChartι K 1),Iso.inv_hom_id_assoc,
    ← Category.assoc,pt_chart,polynomialPoint_comp_translationBy,RingHom.id_apply,
    add_neg_cancel]
end

section
/-! I, §7.1. The marked chart and its reciprocal use the same global coordinate. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}

/-- The same projective identification provides the charts t and 1/t. -/
structure Reciprocal (D : FourPoint ρ p b) extends Chart D where
  e : R ≅ projectiveLine K
  ground_eq : e.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ
  finite_chart : j = polynomialChartι K 1 ≫ e.inv
  last : D.q 3 ≫ e.hom = polynomialPoint K (RingHom.id K) 0 0

theorem situated_both (D : FourPoint ρ p b) (e : R ≅ projectiveLine K)
    (g : e.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ) : Nonempty (Reciprocal D) := by
  have m := (D.ends (p (closedPoint K))).mp D.inside
  obtain ⟨w,s,l,r⟩ := marked_iso e g D.mark (D.rational 3) (m 3)
  let j := polynomialChartι K 1 ≫ w.inv
  have h : j ≫ ρ = base K := by
    rw [show j = polynomialChartι K 1 ≫ w.inv from rfl,Category.assoc,← s,
      Iso.inv_hom_id_assoc,polynomialChartι_over]
  have u : pt 0 ≫ j = p := by
    unfold j
    rw [← Category.assoc,pt_chart,← r,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have t := chart_range w l
  have hx (i : Fin 3) := (t _).mpr (D.separate i.castSucc 3 (Fin.castSucc_ne_last i))
  choose z v using fun i : Fin 3 => read_point j h (D.rational i.castSucc) (hx i)
  refine ⟨⟨⟨j,inferInstance,h,u,t,z,v,?_,?_⟩,w,s,rfl,l⟩⟩
  · intro i k d
    by_contra a
    apply D.separate i.castSucc k.castSucc (Fin.castSucc_injective _ |>.ne a)
    rw [← v,← v,d]
  intro i a
  apply m i.castSucc
  rw [← v,a,u]
end

end
end EPI.FastChain.Coordinate
