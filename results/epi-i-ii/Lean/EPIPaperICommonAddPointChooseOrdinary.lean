import EPIPaperICommonAddPointSingleModel

/-! I, §8.1. Choose a rational auxiliary point in the smooth locus, off the two nodes and mark, with its actual principal equation. -/

namespace EPI.FastChain.AddPoint
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open FirstRank SecondRank LineCover EPI.Moment
open MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §8.1. The ideal of an ordinary rational point on the punctured line has its linear generator. -/
open Pole Polynomial
variable {z : Fin 3 → K} {O : X.Opens} {R : Type u} [CommRing R]

theorem linear_kernel (α : OpenLine z ≃+* R) (ρ : R →+* K)
    (sc : ∀ t, ρ (α (algebraMap (Polynomial K) (OpenLine z) (Polynomial.C t))) = t) :
    ∃ t, RingHom.ker ρ = Ideal.span
      {α (algebraMap (Polynomial K) (OpenLine z) (Polynomial.X - C t))} := by
  let φ := α.toRingHom.comp (algebraMap (Polynomial K) (OpenLine z))
  let t := ρ (φ Polynomial.X)
  have h : ρ.comp φ = evalRingHom t := by
    apply Polynomial.ringHom_ext
    · exact fun c => (sc c).trans (eval_C (x:=t)).symm
    exact (eval_X (x:=t)).symm
  refine ⟨t,?_⟩
  change RingHom.ker ρ = Ideal.span {φ (Polynomial.X - C t)}
  apply le_antisymm
  · intro x hx
    obtain ⟨n,f,e⟩ := IsLocalization.Away.surj (punctures z) (α.symm x)
    have a := congrArg α e
    rw [map_mul,α.apply_symm_apply] at a
    have v : IsUnit (α (algebraMap (Polynomial K) (OpenLine z) (punctures z) ^ n)) :=
      ((IsLocalization.Away.algebraMap_isUnit (S := OpenLine z) (punctures z)).pow n).map α
    have hf : (ρ.comp φ) f = 0 :=
      RingHom.mem_ker.mp (show φ f ∈ RingHom.ker ρ from a ▸ (RingHom.ker ρ).mul_mem_right _ hx)
    rw [h] at hf
    rw [Ideal.mem_span_singleton]
    apply v.dvd_mul_right.mp
    rw [a]
    exact map_dvd φ (dvd_iff_isRoot.mpr hf)
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  change (ρ.comp φ) (Polynomial.X-C t) = 0
  rw [h]
  change eval t (Polynomial.X-C t) = 0
  rw [eval_sub,eval_X,eval_C,sub_self]
end

section
/-! I, §8.1. The actual ideal of the point in the special fibre has the required factor in the fixed normalization chart. -/
open Pole
variable [X.Over (Spec (.of K))] {z : Fin 3 → K} {E : ℤ} {H : Pole.Branches}
    {I : X.IdealSheafData} {D : Frame M U (Fin (m+1))} {u : IsAffineOpen U}
    {q : Spec (.of K) ⟶ X}

theorem point_factor [QuasiCompact q]
    (Z : Marked D u I z H E) (base : OverField Z)
    (hq : q ≫ (X ↘ Spec (.of K)) = 𝟙 _) (v : ⊤ ≤ q ⁻¹ᵁ Z.O) :
    ∃ t, q.ker.ideal ⟨Z.O,Z.ends.aff⟩ = Ideal.span {factor Z.α t} := by
  rw [readAt_ker v]
  apply linear_kernel Z.α (LineCover.readAt q v)
  intro t
  rw [base t,readAt_base hq]
end

section
/-! I, §8.1. Rational points are dense on the punctured line over any infinite residue field. -/
open Pole
variable [X.Over (Spec (.of K))] {z : Fin 3 → K} {E : ℤ} {H : Pole.Branches}
    {I : X.IdealSheafData} {D : Frame M U (Fin (m+1))} {u : IsAffineOpen U}
    {q : Spec (.of K) ⟶ X}

theorem evaluate_away [Infinite K] {r : OpenLine z} (hr : r ≠ 0) :
    ∃ f : OpenLine z →+* K, (∀ c, f (algebraMap (Polynomial K) (OpenLine z)
      (Polynomial.C c)) = c) ∧ f r ≠ 0 := by
  obtain ⟨n,p,v⟩ := IsLocalization.Away.surj (punctures z) r
  have hp : p ≠ 0 := by
    intro k
    rw [k,map_zero] at v
    have w := (IsLocalization.Away.algebraMap_isUnit (S:=OpenLine z) (punctures z)).pow n
    exact hr (w.mul_left_inj.mp (v.trans (zero_mul _).symm))
  have k : ∃ t : K, Polynomial.eval t (p * punctures z) ≠ 0 := by
    by_contra! h
    have e := Polynomial.eq_of_infinite_eval_eq (p * punctures z) 0
      (by simpa [h] using (Set.infinite_univ : (Set.univ : Set K).Infinite))
    exact mul_ne_zero hp (punctures_ne z) e
  obtain ⟨t,ht⟩ := k
  rw [Polynomial.eval_mul] at ht
  have u : IsUnit (Polynomial.evalRingHom t (punctures z)) :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul ht)
  refine ⟨transfer u,fun c => (transfer_eq u _).trans Polynomial.eval_C,?_⟩
  intro b
  have y := congrArg (transfer u) v
  rw [map_mul,b,zero_mul,transfer_eq] at y
  exact left_ne_zero_of_mul ht y.symm

theorem rational_in [Infinite K] (Z : Marked D u I z H E) (base : OverField Z)
    (W : X.Opens) (w : Nonempty (Z.O ⊓ W : X.Opens)) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧ ⊤ ≤ q ⁻¹ᵁ (Z.O ⊓ W) := by
  obtain ⟨x⟩ := w
  obtain ⟨r,a,n⟩ := Z.ends.aff.exists_basicOpen_le x x.property.1
  have b : r ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at n
    exact n
  obtain ⟨f,h,k⟩ := evaluate_away (z:=z) (r:=Z.α.symm r)
    (fun e => b (Z.α.symm.injective (e.trans (map_zero _).symm)))
  let g := f.comp Z.α.symm.toRingHom
  have m (c : K) : g (algebraMap K Γ(X,Z.O) c) = c := by
    rw [← base c]
    exact (congrArg f (Z.α.symm_apply_apply _)).trans (h c)
  exact ⟨_,affinePoint_base Z.ends.aff g m,
    (affinePoint_basic Z.ends.aff g k).trans (Scheme.Hom.preimage_mono _ a)⟩
end

section
/-! I, §8.1. Choose the auxiliary point on the smooth chart away from both nodes and the mark. -/
open Pole
variable [X.Over (Spec (.of K))] {z : Fin 3 → K} {E : ℤ} {H : Pole.Branches}
    {I : X.IdealSheafData} {D : Frame M U (Fin (m+1))} {u : IsAffineOpen U}
    {q : Spec (.of K) ⟶ X}

open TopologicalSpace Scheme.IdealSheafData

theorem choose_ordinary [IsIntegral X] [Infinite K] [IsSeparated (X ↘ Spec (.of K))]
    (Z : Marked D u I z H E) (base : OverField Z)
    {y : X} (v : y ∈ U) (s : y ∈ I.support) :
    ∃ (q : Spec (.of K) ⟶ X) (hq : q ≫ (X ↘ Spec (.of K)) = 𝟙 _),
    let _ := q.isClosedImmersion_of_comp_eq_id hq
    ⊤ ≤ q ⁻¹ᵁ U ∧ Z.ends.x ∉ q.ker.support ∧ Z.ends.y ∉ q.ker.support ∧
      (∀ x, q x ∉ I.support) ∧
      ∃ t, q.ker.ideal ⟨Z.O,Z.ends.aff⟩ = Ideal.span {factor Z.α t} := by
  obtain ⟨hx,_,he⟩ := Z.parameter v s
  have g : genericPoint X ∈ U := contains U ⟨⟨y,v⟩⟩
  have t : genericPoint X ∉ I.support := by
    intro h
    have a := mem_support_iff.mp h ⟨U,u⟩
    apply (Scheme.mem_zeroLocus_iff _ _ _).mp a (Z.φ Polynomial.X)
      (by change _ ∈ I.ideal ⟨U,u⟩; rw [he]; exact Ideal.subset_span (Set.mem_singleton _))
    apply contains
    by_contra e
    exact hx ((AlgebraicGeometry.basicOpen_eq_bot_iff _).mp
      ((Opens.not_nonempty_iff_eq_bot _).mp (fun ⟨x,hx⟩ => e ⟨⟨x,hx⟩⟩)))
  have avoid (x : X) (c : IsClosed ({x} : Set X)) : genericPoint X ∉ ({x} : Set X) := by
    intro h
    have a : y ∈ closure ({genericPoint X} : Set X) :=
      specializes_iff_mem_closure.mp (genericPoint_specializes y)
    rw [show genericPoint X = x from h,c.closure_eq] at a
    exact t (by rw [show genericPoint X = x from h,← show y = x from a]; exact s)
  let W := U ⊓ I.support.compl ⊓ (⟨_,Z.ends.firstClosed.isOpen_compl⟩ : X.Opens) ⊓
    (⟨_,Z.ends.lastClosed.isOpen_compl⟩ : X.Opens)
  obtain ⟨q,hq,w⟩ := rational_in Z base W
    ⟨⟨genericPoint X,Z.j.le g,⟨⟨g,t⟩,avoid _ Z.ends.firstClosed⟩,avoid _ Z.ends.lastClosed⟩⟩
  let _ := q.isClosedImmersion_of_comp_eq_id hq
  have ww (x) : q x ∈ Z.O ⊓ W := w (show x ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
  have clr : (q.ker.support : Set X) = Set.range q := by
    rw [q.support_ker,q.isClosedEmbedding.isClosed_range.closure_eq]
  refine ⟨q,hq,fun x _ => (ww x).2.1.1.1,?_,?_,fun x => (ww x).2.1.1.2,
    point_factor Z base hq (fun x _ => (ww x).1)⟩
  · intro a
    obtain ⟨x,e⟩ : Z.ends.x ∈ Set.range q := by rw [← clr]; exact a
    exact (ww x).2.1.2 e
  · intro a
    obtain ⟨x,e⟩ : Z.ends.y ∈ Set.range q := by rw [← clr]; exact a
    exact (ww x).2.2 e
end

end
end EPI.FastChain.AddPoint
