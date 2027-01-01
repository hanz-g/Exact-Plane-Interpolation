import EPIPaperICommonCoordinateAtInfinity

/-! I, §7.1. Choose the affine parameter with the given origin and the given pole. -/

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
/-! I, §7.1. Move the marked point to zero by a polynomial translation. -/
def shift (a : K) : line K ⟶ line K :=
  Spec.map (algEquivAevalXAddC a).toRingEquiv.toCommRingCatIso.hom

instance (a : K) : IsIso (shift a) := by
  unfold shift
  infer_instance

theorem shift_base (a : K) : shift a ≫ base K = base K := by
  unfold shift base
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change algEquivAevalXAddC a (algebraMap K K[X] c) = _
  exact (algEquivAevalXAddC a).commutes _

theorem zero_shift (a : K) : pt 0 ≫ shift a = pt a := by
  rw [pt,pt,shift,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro t
    change eval 0 (algEquivAevalXAddC a (C t)) = eval a (C t)
    rw [algEquivAevalXAddC_apply,aeval_C,eval_C]
    exact eval_C
  change eval 0 (algEquivAevalXAddC a X) = eval a X
  rw [algEquivAevalXAddC_apply,aeval_X,eval_add,eval_X,eval_C,zero_add,eval_X]

theorem center (j : line K ⟶ R) [IsOpenImmersion j] (u : j ≫ ρ = base K)
    (w : p ≫ ρ = 𝟙 _) (h : p (closedPoint K) ∈ Set.range j) :
    ∃ l : line K ⟶ R, IsOpenImmersion l ∧ l ≫ ρ = base K ∧ pt 0 ≫ l = p ∧
      Set.range l = Set.range j := by
  obtain ⟨a,rfl⟩ := read_point j u w h
  refine ⟨shift a ≫ j,inferInstance,by rw [Category.assoc,u,shift_base],
    by rw [← Category.assoc,zero_shift],?_⟩
  change Set.range (j ∘ shift a) = _
  rw [Set.range_comp,(shift a).surjective.range_eq,Set.image_univ]
end

section
/-! I, §7.1. A chart centered at the mark with the prescribed end at infinity. -/
theorem choose_coordinate (e : R ≅ projectiveLine K)
    (g : e.hom ≫ projectiveLine K ↘ Spec (.of K) = ρ) (w : p ≫ ρ = 𝟙 _)
    {q : Spec (.of K) ⟶ R} (u : q ≫ ρ = 𝟙 _) (d : p (closedPoint K) ≠ q (closedPoint K)) :
    ∃ j : line K ⟶ R, IsOpenImmersion j ∧ j ≫ ρ = base K ∧ pt 0 ≫ j = p ∧
      ∀ y, y ∈ Set.range j ↔ y ≠ q (closedPoint K) := by
  obtain ⟨i,a,h,v⟩ := chart_at (t:=q ≫ e.hom) (by rw [Category.assoc,g,u])
  have s := change_target e i (q (closedPoint K)) v
  obtain ⟨j,b,t,m,l⟩ := center (i ≫ e.inv) (by rw [Category.assoc,← g,Iso.inv_hom_id_assoc,h])
    w ((s _).mpr d)
  exact ⟨j,b,t,m,fun y => by rw [l];exact s y⟩
end

end
end EPI.FastChain.Coordinate
