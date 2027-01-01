import BiranIINativeEtaleMarkedQuotientFinite
import BiranIINativeMarkedFatLineGround
import BiranIINativeWeightedTupleSectionsFinite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Exact triangular length of the genuine original weighted fat-line
Γ, preserving the original finite theorem and all marked chart
identities. Reuse the actual marked quotient length and literal CRT
sections equivalence. No duplicate rank or numerical proof. -/
namespace BiranII.OriginalMarkedWeightedJetSectionsFinite
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeClosedLineDiagram
open BiranII.NativeEtaleMarkedQuotientFinite BiranII.NativeMarkedFatLineGround
open BiranII.NativeWeightedTupleSectionsFinite EPIOneMarkedRees
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_original_marked_weighted_jet_sections_exact_length
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
    (w : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤) ∧
      Module.finrank k Γ(nativePushPullLine K.subschemeι D₀,⊤) = BiranII.jetLength w := by
  classical
  intro K overY
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i : ι, IsClosedImmersion (p i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
  let _ : ∀ i : ι, QuasiCompact (p i) := fun i => by
    constructor
    intro V _ _
    exact (Set.toFinite ((p i) ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  have hK (i : ι) : ((p i).ker.support : Set ↥Y) = Set.range (p i) := by
    rw [Scheme.Hom.support_ker,(p i).isClosedEmbedding.isClosed_range.closure_eq]
  have hDis : Pairwise (fun a b : ι =>
      Disjoint (((p a).ker).support : Set ↥Y) (((p b).ker).support : Set ↥Y)) := by
    intro a b hab
    rw [hK a,hK b]
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (avoid a b (Ne.symm hab)) (owns a hx) hy
  have hLen (a : (Finset.univ : Finset ι)) :
      Module.Finite k Γ(nativePushPullLine ((p a.val).ker ^ w a.val).subschemeι D₀,⊤) ∧
      Module.finrank k Γ(nativePushPullLine ((p a.val).ker ^ w a.val).subschemeι D₀,⊤) = BiranII.tri (w a.val) := by
    let i := a.val
    let r : A i →ₐ[k] k := originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
    have hr : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v i = p i :=
      original_surface_affine_point_reads_label (v := v i) (p := p i) (π := π)
        (hp := owns i) (hv := hv i) (hpk := hbase i)
    obtain ⟨e⟩ := actual_native_marked_fat_line_ground k (A i) (p i) (v i) (hv i) r hr (w i) D₀ hD₀
    have he : (coord i).toRingHom.Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hEtale i)
    let pt : k × k := (r (coord i (MvPolynomial.X 0)),r (coord i (MvPolynomial.X 1)))
    have hp : r.toRingHom.comp (coord i).toRingHom = MvPolynomial.eval (markCoordinate pt) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change r (coord i (MvPolynomial.C c)) = MvPolynomial.eval (markCoordinate pt) (MvPolynomial.C c)
        rw [MvPolynomial.algHom_C,r.commutes,Algebra.algebraMap_self_apply,MvPolynomial.eval_C]
      · intro b
        change r (coord i (MvPolynomial.X b)) = MvPolynomial.eval (markCoordinate pt) (MvPolynomial.X b)
        rw [MvPolynomial.eval_X]
        fin_cases b <;> rfl
    obtain ⟨hF,hLen⟩ := actual_native_etale_marked_quotient_exact_length k (A i) (coord i) he r pt hp (w i)
    let _ : Module.Finite k (A i ⧸ (RingHom.ker r.toRingHom)^w i) := hF
    exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans hLen⟩
  obtain ⟨hF,hL⟩ := actual_native_weighted_tuple_sections_exact_length k Finset.univ
    (fun i => (p i).ker) w K rfl hDis D₀ hD₀ (fun a => (hLen a).1)
  refine ⟨hF,hL.trans ?_⟩
  calc
    _ = ∑ a : (Finset.univ : Finset ι), BiranII.tri (w a.val) :=
      Finset.sum_congr rfl (fun a _ => (hLen a).2)
    _ = BiranII.jetLength w := Finset.sum_attach (Finset.univ : Finset ι) (fun i => BiranII.tri (w i))

theorem actual_original_marked_weighted_jet_sections_finite
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
    (w : ι → ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let K : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ w i
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤) :=
  (actual_original_marked_weighted_jet_sections_exact_length π p hbase A v hv avoid owns coord hEtale w D₀ hD₀).1
end
end BiranII.OriginalMarkedWeightedJetSectionsFinite
