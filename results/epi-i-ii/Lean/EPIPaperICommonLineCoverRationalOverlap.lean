import EPIPaperICommonLineCoverHorizontalPoint

/-! I, §§7–8. Rational points in open sets of the normalization, and nonvanishing of its marked coordinate on the overlap. Infinitude suffices. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X : Scheme.{u}} {U O W : X.Opens} {M T : X.Modules} {ι : Type} {K : Type u} [Field K]
attribute [local instance] openAlgebra
variable [X.Over (Spec (.of K))]

section
/-! A polynomial coordinate on an affine chart gives rational points in every principal open over an infinite field. -/
theorem AffineFrame.eval_nonzero [Infinite K] (A : AffineFrame K ι M U)
    {r : Γ(X,U)} (n : r ≠ 0) :
    ∃ f : Γ(X,U) →+* K, (∀ c, f (algebraMap K Γ(X,U) c) = c) ∧ f r ≠ 0 := by
  have w : ∃ t : K, Polynomial.eval t (A.poly.symm r) ≠ 0 := by
    by_contra! h
    have e := Polynomial.eq_of_infinite_eval_eq (A.poly.symm r) 0 (by simpa [h] using (Set.infinite_univ : (Set.univ : Set K).Infinite))
    exact n (A.poly.symm.injective (e.trans (map_zero _).symm))
  obtain ⟨t,ht⟩ := w
  refine ⟨(Polynomial.evalRingHom t).comp A.poly.symm.toRingEquiv.toRingHom,fun c => ?_,ht⟩
  change Polynomial.eval t (A.poly.symm (algebraMap K Γ(X,U) c)) = c
  rw [A.poly.symm.commutes]
  exact Polynomial.eval_C

theorem affinePoint_base (a : IsAffineOpen U) (f : Γ(X,U) →+* K)
    (h : ∀ c, f (algebraMap K Γ(X,U) c) = c) :
    (Spec.map (CommRingCat.ofHom f) ≫ a.fromSpec) ≫ (X ↘ Spec (.of K)) = 𝟙 _ := by
  have e : (CommRingCat.ofHom (baseRingToGlobalSections K X)) ≫
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ (CommRingCat.ofHom f) = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    exact h
  rw [← Scheme.toSpecΓ_SpecMap_baseRingToGlobalSections,Category.assoc,
    ← Category.assoc a.fromSpec,a.fromSpec_toSpecΓ,← Category.assoc,
    ← Spec.map_comp,← Spec.map_comp,e,Spec.map_id]
end

section
/-! Rational points meet any nonempty open in the chart. Algebraic closure is not used. -/
omit [X.Over (Spec (.of K))] in
theorem affinePoint_basic (a : IsAffineOpen U) (f : Γ(X,U) →+* K) {r : Γ(X,U)} (h : f r ≠ 0) :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ a.fromSpec) ⁻¹ᵁ X.basicOpen r := by
  rw [Scheme.Hom.comp_preimage,a.fromSpec_preimage_basicOpen]
  intro x _
  change f r ∉ (x : PrimeSpectrum K).asIdeal
  have : (x : PrimeSpectrum K).asIdeal.IsPrime := (x : PrimeSpectrum K).isPrime
  exact Ideal.notMem_of_isUnit _ (isUnit_iff_ne_zero.mpr h)

theorem AffineFrame.rational_in [Infinite K] (A : AffineFrame K ι M U) (a : IsAffineOpen U)
    (W : X.Opens) (w : Nonempty (U ⊓ W : X.Opens)) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧ ⊤ ≤ q ⁻¹ᵁ (U ⊓ W) := by
  obtain ⟨x⟩ := w
  obtain ⟨r,u,n⟩ := a.exists_basicOpen_le x x.property.1
  have b : r ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at n
    exact n
  obtain ⟨f,h,k⟩ := A.eval_nonzero b
  exact ⟨_,affinePoint_base a f h,(affinePoint_basic a f k).trans (Scheme.Hom.preimage_mono _ u)⟩
end

section
/-! The reciprocal-coordinate overlap misses the marked zero. A single ideal generator on the marked chart suffices. -/
variable {A : AffineFrame K ι M U} {B : AffineFrame K ι M O} {d : ι → ℤ}

theorem Diagonal.coord_open (h : Diagonal A B d) :
    U ⊓ O ≤ X.basicOpen (A.poly Polynomial.X) := by
  let j := SplitChart.left U O
  have e : IsUnit (X.presheaf.map j.op (A.poly Polynomial.X)) := h.chart.unit
  exact (X.basicOpen_of_isUnit e).symm.le.trans (X.basicOpen_restrict j _)

theorem Diagonal.off_zero (h : Diagonal A B d) {Y : Scheme.{u}} (ν : X ⟶ Y)
    {V : Y.Opens} (a : IsAffineOpen V) (j : ν ⁻¹ᵁ V ⟶ U)
    {I : Y.IdealSheafData} (k : (I.support : Set Y) ⊆ V)
    {r : Γ(Y,V)} (m : r ∈ I.ideal ⟨V,a⟩)
    (p : ν.app V r = baseMap j (A.poly Polynomial.X)) :
    U ⊓ O ≤ ν ⁻¹ᵁ I.support.compl := by
  intro x hx
  change ν x ∉ I.support
  intro y
  have t := Scheme.IdealSheafData.mem_support_iff.mp y ⟨V,a⟩
  apply (Scheme.mem_zeroLocus_iff _ _ _).mp t r m
  change x ∈ ν ⁻¹ᵁ (Y.basicOpen r)
  rw [Scheme.preimage_basicOpen,p]
  change x ∈ X.basicOpen (X.presheaf.map j.op (A.poly Polynomial.X))
  rw [Scheme.basicOpen_res]
  exact ⟨k y,h.coord_open hx⟩
end

section
/-! Pick the extra point on both normalized charts and inside any nonempty open, even over a nonclosed infinite field. -/
theorem AffineFrame.nonempty (A : AffineFrame K ι M U) (a : IsAffineOpen U) :
    Nonempty U := by
  let f : Γ(X,U) →+* K :=
    (Polynomial.evalRingHom 0).comp A.poly.symm.toRingEquiv.toRingHom
  let x := Spec.map (CommRingCat.ofHom f) (IsLocalRing.closedPoint K)
  refine ⟨⟨a.fromSpec x,?_⟩⟩
  change x ∈ a.fromSpec ⁻¹ᵁ U
  rw [a.fromSpec_preimage_self]
  trivial

variable {A : AffineFrame K ι M U} {B : AffineFrame K ι M O} {d : ι → ℤ}
variable [IsIntegral X] [Infinite K]

theorem AffineFrame.choose_on_overlap (A : AffineFrame K ι M U) (B : AffineFrame K ι M O)
    (a : IsAffineOpen U) (b : IsAffineOpen O) (w : Nonempty W) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      ⊤ ≤ q ⁻¹ᵁ U ∧ ⊤ ≤ q ⁻¹ᵁ O ∧ ⊤ ≤ q ⁻¹ᵁ W := by
  have m : Nonempty (U ⊓ (O ⊓ W) : X.Opens) :=
    meet (A.nonempty a) (meet (B.nonempty b) w)
  obtain ⟨q,h,e⟩ := A.rational_in a _ m
  rw [Scheme.Hom.preimage_inf,Scheme.Hom.preimage_inf,le_inf_iff,le_inf_iff] at e
  exact ⟨q,h,e.1,e.2.1,e.2.2⟩
end

end
end EPI.FastChain.LineCover
