import BiranIINativeSelectedFormalWitnessRankOpen
import BiranIINativeScalarWeightedLineFinite
import BiranIINativeOriginalRosterConfigurationOpen
import BiranIINativeOriginalMarkChartDomain
import BiranIINativeOrderedCartesianMarkedSections
import BiranIINativeMarkedSectionsConfigurationPoint
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The actual original selected-family witness bound gives a genuinely
dense open on the original configuration scheme of distinct points.
The original formal marked witness itself is a field-valued point in
that open. Every actual field-valued point there determines its
labelled marks in the literal Cartesian fibre, and the same native
weighted ideal-tensored line satisfies the actual upper/lower bounds.
No extra support, chart-domain, or tuple-identification assumptions. -/
namespace BiranII.NativeSelectedFormalWitnessConfigurationBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeAffineMarkParameterRing BiranII.NativeWeightedLineKernel
open BiranII.NativeSelectedFormalWitnessRankOpen BiranII.NativeOriginalRosterConfigurationOpen
open BiranII.NativeOriginalMarkChartDomain BiranII.NativeOrderedSchemePower
open BiranII.NativeOrderedDistinctConfiguration BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeMarkedSectionsConfigurationPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_selected_formal_witness_configuration_bound
    {k F₀ : Type u} [Field k] [IsAlgClosed k] [Field F₀] [Algebra k F₀]
    {X Y₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y₀.Over (Spec (CommRingCat.of F₀))]
    [CompactSpace X] [IsIntegral X] [Smooth (X ↘ Spec (CommRingCat.of k))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g₀ : Y₀ ⟶ X) (H₀ : IsPullback g₀ (Y₀ ↘ Spec (CommRingCat.of F₀)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F₀))))
    (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀) [Module.Finite k Γ(D₀,⊤)]
    {ι : Type u} (s : Finset ι)
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (X ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (φ : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i) (hφ : ∀ i, (φ i).toRingHom.Etale)
    (e : ∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
      D₀.restrict (v i).opensRange.ι)
    (m₀ : ι → (Spec (CommRingCat.of F₀) ⟶ Y₀)) [∀ i, IsClosedImmersion (m₀ i)]
    (hm₀ : ∀ i, m₀ i ≫ (Y₀ ↘ Spec (CommRingCat.of F₀)) = 𝟙 _)
    (hm₀Inj : Function.Injective (fun a : s => m₀ a.val))
    (q₀ : ∀ i, A i →ₐ[k] F₀)
    (hMark₀ : ∀ i, m₀ i ≫ g₀ = Spec.map (CommRingCat.ofHom (q₀ i).toRingHom) ≫ v i)
    (w : ι → ℕ) (bnd : ℤ)
    (hBound : (Module.finrank F₀ (LinearMap.ker (nativeGroundWeightedTupleEval F₀
      s (fun i => (m₀ i).ker) w ((Scheme.Modules.pullback g₀).obj D₀))) : ℤ) ≤ bnd) :
    let p := X ↘ Spec (CommRingCat.of k)
    let n := Fintype.card s
    let w' : s → ℕ := fun a => w a.val
    ∃ G : (orderedPower p n).Opens,
      Dense (G : Set (orderedPower p n)) ∧
      Dense ((orderedDistinctOpen p n).ι ⁻¹' (G : Set (orderedPower p n))) ∧
      (∃ t₀ : Spec (CommRingCat.of F₀) ⟶ orderedPower p n,
        t₀ ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F₀)) ∧
        (∀ a : s, t₀ ≫ orderedProjection p n (Fintype.equivFin s a) = m₀ a.val ≫ g₀) ∧
        ∀ x : Spec (CommRingCat.of F₀), t₀ x ∈ G ∧ t₀ x ∈ orderedDistinctOpen p n) ∧
      ∀ (F : Type u) [Field F] [Algebra k F] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of F))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) p
          (Spec.map (CommRingCat.ofHom (algebraMap k F))))
        (t : Spec (CommRingCat.of F) ⟶ orderedPower p n)
        (ht : t ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
        (x : Spec (CommRingCat.of F)) (_hG : t x ∈ G) (_hDist : t x ∈ orderedDistinctOpen p n),
        let m (a : s) := configurationMark g H t ht a
        let Q := (Scheme.Modules.pullback g).obj D₀
        let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset s), ((m a).ker) ^ w' a
        let L := siteTensor Q K.sheaf
        Module.Finite F Γ(L,⊤) ∧
        (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
        max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength w' : ℤ)) 0 ≤
          (Module.finrank F Γ(L,⊤) : ℤ) ∧
        (Subsingleton (Cohomology D₀ 2) →
          max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
            (Module.finrank k (Cohomology D₀ 1) : ℤ) +
            (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength w' : ℤ)) 0 ≤
            (Module.finrank F Γ(L,⊤) : ℤ)) := by
  classical
  intro p n w'
  let A' (a : s) := A a.val
  let v' (a : s) := v a.val
  let _ : ∀ a : s, IsOpenImmersion (v' a) :=
    fun a => inferInstanceAs (IsOpenImmersion (v a.val))
  have hA (a : s) : IsDomain (A' a) ∧ Algebra.FiniteType k (A' a) :=
    (actual_original_mark_chart_domain_finiteType p (A' a) (v' a) (hv a.val) (q₀ a.val)).2
  obtain ⟨δ,hδ,hEval⟩ := actual_native_selected_formal_witness_rank_open g₀ H₀ D₀ hD₀
    s A v hv φ hφ e m₀ hm₀ q₀ hMark₀ w bnd hBound
  have hδne : δ ≠ 0 := by
    intro hz
    apply hδ
    rw [hz,map_zero]
  obtain ⟨G,hDense,hDenseDist,hRead⟩ := actual_original_roster_dense_rank_open
    p A' v' (fun a => hv a.val) (fun a => (hA a).1) (fun a => (hA a).2) δ hδne
  obtain ⟨t₀,ht₀,ht₀P,ht₀Dist⟩ := actual_native_marked_sections_configuration_point
    g₀ H₀ (fun a : s => m₀ a.val) (fun a => hm₀ a.val) hm₀Inj
  have hGood₀ (x : Spec (CommRingCat.of F₀)) : t₀ x ∈ G :=
    (hRead F₀ t₀ ht₀ x).2 ⟨fun a => q₀ a.val,hδ,
      fun a => (ht₀P a).trans (hMark₀ a.val)⟩
  refine ⟨G,hDense,hDenseDist,⟨t₀,ht₀,ht₀P,fun x => ⟨hGood₀ x,ht₀Dist x⟩⟩,?_⟩
  intro F _ _ Y _ g H t ht x hG hDist m Q K L
  obtain ⟨q,hq,hProj⟩ := (hRead F t ht x).1 hG
  obtain ⟨hg,hm,hClosed,hDisj⟩ := actual_ordered_configuration_marks
    (I := s) g H t ht x hDist
  let _ : ∀ a : s, IsClosedImmersion (m a) := hClosed
  refine ⟨?_,hEval F g H m hm q (fun a => (hg a).trans (hProj a)) hDisj hq⟩
  exact BiranII.NativeScalarWeightedLineFinite.actual_native_scalar_weighted_line_finite
    g H D₀ hD₀ (Finset.univ : Finset s) (fun a => (m a).ker) w' hDisj

end
end BiranII.NativeSelectedFormalWitnessConfigurationBound
