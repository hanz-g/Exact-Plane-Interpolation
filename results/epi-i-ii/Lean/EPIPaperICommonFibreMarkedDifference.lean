import EPIPaperICommonFibreFrameTest
import EPIPaperICommonSpecializationCohomology

/-! I, §7.5. An actual pointed chart on which the prescribed polynomial difference lifts, with the full horizontal section and both frames. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! The closed point of a trait section lies on the prescribed closed fibre. A neighbourhood of this point contains the whole section. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
open IsLocalRing
variable (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)

include H₀ s in
theorem closed_mark :
    ∃ Q : Spec (.of K) ⟶ C, Q ≫ (C ↘ Spec (.of K)) = 𝟙 _ ∧
      Q ≫ i = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))) ≫ σ ∧
      i (Q (closedPoint K)) = σ (closedPoint (PowerSeries K)) := by
  let t := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have r : (t ≫ σ) ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _ ≫ t := by
    rw [Category.assoc,s,Category.comp_id,Category.id_comp]
  let Q := H₀.lift _ _ r
  have v : Q ≫ i = t ≫ σ := H₀.lift_fst _ _ r
  refine ⟨Q,H₀.lift_snd _ _ r,v,?_⟩
  have c : t (closedPoint K) = closedPoint (PowerSeries K) := by
    have : IsLocalHom (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))).hom :=
      IsLocalHom.of_surjective _ PowerSeries.constantCoeff_surj
    exact Spec_closedPoint
  change (Q ≫ i) (closedPoint K) = _
  rw [v]
  exact congrArg (fun z => σ z) c

include H₀ s in
theorem still_inside {O : X.Opens} (a : ⊤ ≤ σ ⁻¹ᵁ U) (e : i ⁻¹ᵁ O = i ⁻¹ᵁ U) :
    ⊤ ≤ σ ⁻¹ᵁ O := by
  obtain ⟨Q,_,_,h⟩ := closed_mark H₀ s
  apply (Scheme.preimage_eq_top_of_closedPoint_mem σ _).ge
  rw [← h]
  change Q (closedPoint K) ∈ i ⁻¹ᵁ O
  rw [e]
  change i (Q (closedPoint K)) ∈ U
  rw [h]
  exact a trivial
end

section
/-! Choose a total testing chart realizing any given closed test. Both the generic and closed frames now come from the same actual pair. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
open IsLocalRing
variable (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
variable (cart : σ.ker.IsEffectiveCartier) (P : ∀ W : C.Opens,
  Pair ((pullback i).obj V) W → LineFrame ((pullback i).obj T) W → Prop)
include H H₀ s cart

set_option maxRecDepth 4500 in
theorem realize_chart (h : IsAffineOpen U) (a : ⊤ ≤ σ ⁻¹ᵁ U)
    (t : ∃ t, σ.ker.ideal ⟨U,h⟩ = Ideal.span {t}) (b : Pair V U) (l : LineFrame T U)
    {d : Pair ((pullback i).obj V) (i ⁻¹ᵁ U)} {e : LineFrame ((pullback i).obj T) (i ⁻¹ᵁ U)}
    (q : P _ d e) :
    ∃ (O : X.Opens) (R : TestChart g i σ V T O),
      O ≤ U ∧ i ⁻¹ᵁ O = i ⁻¹ᵁ U ∧ P _ R.c₀ (R.twist.onPreimage i) := by
  have : IsClosedImmersion i := EPI.FastChain.Specialization.closed_immersion H₀
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨O,k,f,r,b',l',c₀,j₀,w⟩ := lift_frame_test i P h b l q
  obtain ⟨c,j⟩ := pair_fibre g k (k.preimage g) b'
  obtain ⟨z,hz⟩ := t
  have t' : ∃ t, σ.ker.ideal ⟨O,k⟩ = Ideal.span {t} :=
    ⟨_,σ.ker.ideal_eq_span_singleton_of_le f hz⟩
  exact ⟨O,⟨s,cart,still_inside H₀ s a r,k,k.preimage g,k.preimage i,t',l',b',c,c₀,j,j₀⟩,
    f,r,w⟩
end

section
/-! A total chart for an extension can be required to meet the closed fibre inside a prescribed neighbourhood of the marked point. -/
open TauCeti.AlgebraicGeometry
variable {A : Type u} [CommRing A] [IsLocalRing A] {C : Scheme.{u}} {i : C ⟶ X}
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of A) ⟶ X}
open IsLocalRing
variable {D N : X.Modules} {j : D ⟶ V} {q : V ⟶ N} {z : j ≫ q = 0}
    [hd : SheafOfModules.isInvertible X D] [hn : SheafOfModules.isInvertible X N]
    [ht : SheafOfModules.isInvertible X T]
    (cart : σ.ker.IsEffectiveCartier) {W : C.Opens} {x : C}
    (hx : i x = σ (closedPoint A)) (hw : x ∈ W)
include cart hd hn ht hx hw

theorem within_mark [IsClosedImmersion i] (r : (ShortComplex.mk j q z).ShortExact) :
    ∃ (O : X.Opens) (h : IsAffineOpen O), i ⁻¹ᵁ O ≤ W ∧ ⊤ ≤ σ ⁻¹ᵁ O ∧
      (∃ t, σ.ker.ideal ⟨O,h⟩ = Ideal.span {t}) ∧
      Nonempty (LineFrame T O) ∧ Nonempty (Pair V O) := by
  obtain ⟨U,k,u,_,⟨l⟩,_,b,_⟩ := cartier_chart (T:=T) σ r cart
  obtain ⟨G₀,hA,h⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
  let G : X.Opens := ⟨G₀,hA⟩
  have w : i ⁻¹ᵁ G = W := TopologicalSpace.Opens.ext h
  have a : σ (closedPoint A) ∈ G := by
    rw [← hx]
    change x ∈ i ⁻¹ᵁ G
    rwa [w]
  obtain ⟨O,v,ho,t,_,ht'⟩ := cart.exists_eq_span_singleton_le (U ⊓ G)
    (x:=σ (closedPoint A)) ⟨u trivial,a⟩
  let f : O.val ⟶ U := homOfLE (v.trans inf_le_left)
  obtain ⟨c,_⟩ := restrict_pair f k O.property b
  refine ⟨O.val,O.property,?_,(Scheme.preimage_eq_top_of_closedPoint_mem σ ho).ge,
    ⟨t,ht'⟩,⟨l.restrict f⟩,⟨c⟩⟩
  rw [← w]
  exact (TopologicalSpace.Opens.map i.base).monotone (v.trans inf_le_right)
end

section
/-! Any local binary basis and twisting generator around the chosen closed point admit a common lift on a chart of the Cartier section. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
open IsLocalRing
variable {D N : X.Modules} {j : D ⟶ V} {q : V ⟶ N} {z : j ≫ q = 0}
    [hd : SheafOfModules.isInvertible X D] [hn : SheafOfModules.isInvertible X N]
    [ht : SheafOfModules.isInvertible X T]
    (cart : σ.ker.IsEffectiveCartier) {W : C.Opens} {x : C}
    (hx : i x = σ (closedPoint (PowerSeries K))) (hw : x ∈ W)
variable (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
include H H₀ s cart hd hn ht hx hw

set_option maxRecDepth 5000 in
theorem chosen_mark (r : (ShortComplex.mk j q z).ShortExact) (a : IsAffineOpen W)
    (d : Pair ((pullback i).obj V) W) (e : LineFrame ((pullback i).obj T) W) :
    ∃ (O : X.Opens) (R : TestChart g i σ V T O) (f : i ⁻¹ᵁ O ⟶ W),
      (∀ j, R.c₀ j = shrink ((pullback i).obj V) f (d j)) ∧
      (R.twist.onPreimage i).section₀ = (e.restrict f).section₀ := by
  have : IsClosedImmersion i := EPI.FastChain.Specialization.closed_immersion H₀
  obtain ⟨U,h,p,u,t,⟨l⟩,⟨b⟩⟩ := within_mark (T:=T) cart hx hw r
  let P := fun (Z : C.Opens) (c : Pair ((pullback i).obj V) Z)
      (l₀ : LineFrame ((pullback i).obj T) Z) =>
    ∃ f : Z ⟶ W, (∀ j, c j = shrink ((pullback i).obj V) f (d j)) ∧
      l₀.section₀ = (e.restrict f).section₀
  obtain ⟨c,hc⟩ := restrict_pair (homOfLE p) a (h.preimage i) d
  have q₀ : P _ c (e.restrict (homOfLE p)) := ⟨_,fun j => (hc j).symm,rfl⟩
  obtain ⟨O,R,_,_,q'⟩ := realize_chart g H H₀ s cart P h u t b l q₀
  exact ⟨O,R,q'⟩
end

section
/-! Lift the difference direction from the prescribed polynomial columns. Agreement holds on the full closed chart, in particular modulo the cube of the marking ideal. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
open IsLocalRing
variable {D N : X.Modules} {j : D ⟶ V} {q : V ⟶ N} {z : j ≫ q = 0}
    [hd : SheafOfModules.isInvertible X D] [hn : SheafOfModules.isInvertible X N]
    [ht : SheafOfModules.isInvertible X T]
    (cart : σ.ker.IsEffectiveCartier) {W : C.Opens} {x : C}
    (hx : i x = σ (closedPoint (PowerSeries K))) (hw : x ∈ W)
variable (s : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
include H H₀ s cart hd hn ht hx hw

set_option maxRecDepth 5000 in
theorem chosen_difference (r : (ShortComplex.mk j q z).ShortExact) (a : IsAffineOpen W)
    (d : Pair ((pullback i).obj V) W) (e : LineFrame ((pullback i).obj T) W) :
    ∃ (O : X.Opens) (R : TestChart g i σ V T O) (f : i ⁻¹ᵁ O ⟶ W)
      (B : Pair ((pullback i).obj V) (i ⁻¹ᵁ O)),
      (∀ j, B j = shrink ((pullback i).obj V) f (d j)) ∧
      (R.twist.onPreimage i).section₀ = (e.restrict f).section₀ ∧
      R.c₀ false = B true - B false ∧ R.c₀ true = B false ∧
      R.c₀.repr (B true - B false) true ∈
        (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ O,R.k₀⟩ ^ 3 := by
  obtain ⟨D₀,h,k⟩ := EPI.FastChain.difference_basis d
  obtain ⟨O,R,f,hd₀,he⟩ := chosen_mark g H H₀ cart hx hw s r a D₀ e
  obtain ⟨B,hb⟩ := restrict_pair f a R.k₀ d
  have v : R.c₀ false = B true - B false := by rw [hd₀,h,map_sub,hb,hb]
  refine ⟨O,R,f,B,fun j => (hb j).symm,he,v,?_,?_⟩
  · rw [hd₀,k,hb]
  have h₀ : R.c₀.repr (R.c₀ false) true = 0 :=
    (congrArg (fun y => y true) (R.c₀.repr_self false)).trans (Finsupp.single_eq_of_ne (by decide))
  rw [← v,h₀]
  exact Ideal.zero_mem _
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
