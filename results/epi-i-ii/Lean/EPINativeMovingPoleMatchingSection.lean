import EPINativeCurveFinitePointAvoidance
import EPINativeTriplePointMatchSections
import EPINativeClosedBundleSectionKernel
import EPINativeIdealTensorLineGeneration
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! The true degree-five complementary section for a fixed actual pole
section ℓ with a simple zero at R₁ on the same curve. It lies in the
literal M(-3P)(-R₁) ideal tensor, has nonzero value at every residual zero
of ℓ and at Q₀, and determines the actual full triple-point iso θ.
No independently chosen motion, arbitrary extension or jet rank premise. -/
namespace EPI.NativeMovingPoleMatchingSection
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology sections_injective)
open scoped AlgebraicGeometry
universe u

theorem actual_native_moving_pole_matching_section
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (p q₀ q : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq₀ : q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hn₀ : q₀ (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k))
    (hn : q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k))
    (M L : InvertibleSheaf X) (hm : M.eulerDegree k = 9)
    (hD : (p.ker^3).IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3)
    (l : Γ(L.obj,⊤))
    (hlP : p (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l)
    (hlQ : q₀ (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l)
    (hFin : ((L.obj.nonvanishingLocus l : Set X)ᶜ).Finite) :
    let D := p.ker^3
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    let j := (q.ker^1).subschemeι
    let e := (q₀.ker^3).subschemeι
    ∃ y : Γ(M.obj ⊗ D.sheaf,⊤),
      let m := i.app ⊤ y
      j.pullbackSectionsLE (M.obj ⊗ D.sheaf) ⊤ ⊤ j.preimage_top.ge y = 0 ∧
      j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge m = 0 ∧
      (∀ x : X, x ∉ L.obj.nonvanishingLocus l →
        x ≠ q (IsLocalRing.closedPoint k) → x ∈ M.obj.nonvanishingLocus m) ∧
      q₀ (IsLocalRing.closedPoint k) ∈ M.obj.nonvanishingLocus m ∧
      ∃ θ : (Scheme.Modules.pullback e).obj M.obj ≅ (Scheme.Modules.pullback e).obj L.obj,
        θ.hom.app ⊤ (e.pullbackSectionsLE M.obj ⊤ ⊤ e.preimage_top.ge m) =
          e.pullbackSectionsLE L.obj ⊤ ⊤ e.preimage_top.ge l := by
  classical
  let f := X ↘ Spec (.of k)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 f :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 f
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  let : IsClosedImmersion q₀ := q₀.isClosedImmersion_of_comp_eq_id hq₀
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  let D := p.ker^3
  let J := q.ker^1
  let j := J.subschemeι
  let zP := p (IsLocalRing.closedPoint k)
  let z₀ := q₀ (IsLocalRing.closedPoint k)
  let z := q (IsLocalRing.closedPoint k)
  have hJ₀ : q.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := q) (f := f) (hs := hq)).isEffectiveCartier
  have hJ : J.IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hJ₀ 1
  let : IsIso (q.ker.subschemeι ≫ f) := q.isIso_ker_subschemeι_comp hq
  have hdeg₀ : hJ₀.toInvertibleSheaf.eulerDegree k = -1 :=
    hJ₀.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k q.ker
  have hdeg : hJ.toInvertibleSheaf.eulerDegree k = -1 := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_pow hJ₀ 1,
      pow_one,TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,hdeg₀]
  let W := M.tensorProduct hD.toInvertibleSheaf
  let A := W.tensorProduct hJ.toInvertibleSheaf
  have hW : W.eulerDegree k = 6 := by
    change (M.tensorProduct hD.toInvertibleSheaf).eulerDegree k = 6
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hm,hd]
    norm_num
  have hA : A.eulerDegree k = 5 := by
    change (W.tensorProduct hJ.toInvertibleSheaf).eulerDegree k = 5
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hW,hdeg]
    norm_num
  have hGen : A.IsGloballyGenerated :=
    EPI.NativeCurveFinitePointAvoidance.actual_native_high_degree_line_globally_generated
      k A (by rw [hg,hA]; norm_num)
  have hSupport (v : Spec (.of k) ⟶ X) [IsClosedImmersion v]
      (n : ℕ) (hn : n ≠ 0) :
      ((v.ker^n).support : Set X) = {v (IsLocalRing.closedPoint k)} := by
    have hRange : Set.range v = ({v (IsLocalRing.closedPoint k)} : Set X) :=
      Set.range_eq_singleton (fun x => congrArg v (Subsingleton.elim x (IsLocalRing.closedPoint k)))
    have hClosed : IsClosed ({v (IsLocalRing.closedPoint k)} : Set X) :=
      hRange ▸ v.isClosedEmbedding.isClosed_range
    rw [support_pow _ n hn,Scheme.Hom.support_ker,hRange,hClosed.closure_eq]
  have hDS : (D.support : Set X) = {zP} := hSupport p 3 (by decide)
  have hJS : (J.support : Set X) = {z} := hSupport q 1 (by decide)
  let T : Set X := {z₀} ∪ ((L.obj.nonvanishingLocus l : Set X)ᶜ \ {z})
  have hT : T.Finite := (Set.finite_singleton z₀).union (hFin.subset fun _ hx => hx.1)
  let S := hT.toFinset
  obtain ⟨s,hs⟩ :=
    EPI.NativeCurveFinitePointAvoidance.actual_native_globally_generated_line_finite_nonvanishing
      k A hGen S
  let eW : W.obj ≅ M.obj ⊗ D.sheaf := InvertibleSheaf.tensorProductObjIso M hD.toInvertibleSheaf
  let eA : A.obj ≅ W.obj ⊗ J.sheaf := InvertibleSheaf.tensorProductObjIso W hJ.toInvertibleSheaf
  let b : W.obj ⊗ J.sheaf ⟶ W.obj := W.obj ◁ J.sheafι ≫ (ρ_ W.obj).hom
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let t : Γ(W.obj,⊤) := b.app ⊤ (eA.hom.app ⊤ s)
  let y : Γ(M.obj ⊗ D.sheaf,⊤) := eW.hom.app ⊤ t
  let m : Γ(M.obj,⊤) := i.app ⊤ y
  have hMGen (x : X) (hx : x ∈ T) : x ∈ M.obj.nonvanishingLocus m := by
    have hS : x ∈ S := hT.mem_toFinset.mpr hx
    have hxP : x ≠ zP := by
      intro h
      subst x
      rcases hx with h | h
      · exact hn₀ (Set.mem_singleton_iff.mp h).symm
      · exact h.1 hlP
    have hxR : x ≠ z := by
      intro h
      subst x
      rcases hx with h | h
      · exact hn (Set.mem_singleton_iff.mp h)
      · exact h.2 (Set.mem_singleton z)
    have houtJ : x ∉ J.support := by
      intro h
      have h' : x ∈ (J.support : Set X) := h
      rw [hJS,Set.mem_singleton_iff] at h'
      exact hxR h'
    have houtD : x ∉ D.support := by
      intro h
      have h' : x ∈ (D.support : Set X) := h
      rw [hDS,Set.mem_singleton_iff] at h'
      exact hxP h'
    have ht := EPI.NativeIdealTensorLineGeneration.actual_native_ideal_tensor_line_generation_outside_support
      W J hJ s x houtJ (hs x hS)
    exact EPI.NativeIdealTensorLineGeneration.actual_native_ideal_tensor_line_generation_outside_support
      M D hD t x houtD ht
  have hZ : (q.ker^1).subschemeι.pullbackSectionsLE W.obj ⊤ ⊤
      (q.ker^1).subschemeι.preimage_top.ge t = 0 := by
    let B : W.obj ⊗ J.sheaf ⟶ W.obj ⊗ (𝟙_ X.Modules) := W.obj ◁ J.sheafι
    let : Mono B := (J.shortExact_tensor_toPushforwardSubscheme W.obj).mono_f
    have hB : Function.Injective (B.app ⊤) := sections_injective B
    have hb : Function.Injective (b.app ⊤) := by
      intro u v h
      apply hB
      apply (ConcreteCategory.bijective_of_isIso ((ρ_ W.obj).hom.app ⊤)).injective
      simpa only [b,B,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using h
    exact (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel
      J ((InvertibleSheaf.toFiniteLocallyFree X).obj W) t).mpr
        ⟨eA.hom.app ⊤ s,rfl,fun u hu => hb hu⟩
  have hyNat := j.pullbackSectionsLE_naturality W.obj ⊤ ⊤ j.preimage_top.ge eW.hom t
  have hy : j.pullbackSectionsLE (M.obj ⊗ D.sheaf) ⊤ ⊤ j.preimage_top.ge y = 0 :=
    hyNat.symm.trans ((congrArg (fun u : Γ((Scheme.Modules.pullback j).obj W.obj,⊤) =>
      ((Scheme.Modules.pullback j).map eW.hom).app ⊤ u) hZ).trans
      (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback j).map eW.hom).app ⊤))))
  have hmNat := j.pullbackSectionsLE_naturality (M.obj ⊗ D.sheaf) ⊤ ⊤ j.preimage_top.ge i y
  have hmZero : j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge m = 0 :=
    hmNat.symm.trans ((congrArg (fun u : Γ((Scheme.Modules.pullback j).obj (M.obj ⊗ D.sheaf),⊤) =>
      ((Scheme.Modules.pullback j).map i).app ⊤ u) hy).trans
      (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback j).map i).app ⊤))))
  have hQ : z₀ ∈ M.obj.nonvanishingLocus m := hMGen z₀ (Or.inl (Set.mem_singleton z₀))
  obtain ⟨θ,hθ⟩ := EPI.NativeTriplePointMatchSections.actual_native_triple_point_match_sections
    k q₀ M L m l hQ hlQ
  exact ⟨y,hy,hmZero,fun x hx hne => hMGen x (Or.inr ⟨hx,fun h => hne (Set.mem_singleton_iff.mp h)⟩),
    hQ,θ,hθ⟩

end
end EPI.NativeMovingPoleMatchingSection
