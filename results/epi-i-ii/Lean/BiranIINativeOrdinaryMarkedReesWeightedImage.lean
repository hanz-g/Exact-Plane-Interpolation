import BiranIINativeSelectedWeightedIdealDirectImage
import BiranIIOriginalMarkedCoordinateRegularPair
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! Actual ordinary distinct marked-point weighted ideal on its genuine
Rees atlas. The weighted pullback is the literal product ideal pulled
back along the original blowup projection. The own/foreign labelled
affine readbacks prove the weighted contraction hypotheses, rather
than assuming them. -/
namespace BiranII.NativeOrdinaryMarkedReesWeightedImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.NativeSelectedWeightedIdealDirectImage
open BiranII.OriginalMarkedCoordinateRegularPair
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.NativeIdealDirectImage
open scoped AlgebraicGeometry BigOperators nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u v

private theorem mark_unit_of_disjoint
    {X S V : Scheme.{u}} (m : S ⟶ X) [IsClosedImmersion m] [QuasiCompact m]
    (f : V ⟶ X) (hD : Disjoint (Set.range f) (Set.range m)) :
    m.ker.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  rw [Scheme.IdealSheafData.support_comap] at hx
  change f x ∈ (m.ker.support : Set ↥X) at hx
  rw [Scheme.Hom.support_ker m,m.isClosedEmbedding.isClosed_range.closure_eq] at hx
  exact (Set.disjoint_left.mp hD ⟨x,rfl⟩ hx).elim

private theorem own_mark_ideal_on_affine
    {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} (m : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion m]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (ρ : A →ₐ[k] k)
    (hρ : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ v = m) :
    m.ker.comap v = ofIdealTop ((RingHom.ker ρ.toRingHom).map
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) := by
  let g := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  have H : IsPullback g (𝟙 (Spec (CommRingCat.of k))) v m :=
    IsPullback.of_vert_isIso_mono ⟨hρ.trans (Category.id_comp _).symm⟩
  have hKerPB : (pullback.fst v m).ker = g.ker :=
    (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom (pullback.fst v m)).symm.trans
      (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A) => f.ker)
        H.isoPullback_hom_fst)
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m v,hKerPB]
  exact Scheme.Hom.ker_Spec_map (CommRingCat.ofHom ρ.toRingHom)

theorem actual_native_ordinary_weighted_ideal_own_chart
    {k : Type u} [Field k] {Y : Scheme.{u}} {ι : Type v} [Fintype ι]
    (m : ι → (Spec (CommRingCat.of k) ⟶ Y)) [∀ i, IsClosedImmersion (m i)]
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (ρ : ∀ i, A i →ₐ[k] k)
    (hρ : ∀ i, Spec.map (CommRingCat.ofHom (ρ i).toRingHom) ≫ v i = m i)
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (m l)))
    (w : ι → ℕ) (i : ι) :
    (∏ a ∈ (Finset.univ : Finset ι), ((m a).ker)^w a).comap (v i) =
      ofIdealTop ((((RingHom.ker (ρ i).toRingHom)^w i)).map
        (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) := by
  classical
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ a : ι, QuasiCompact (m a) := fun a => by
    constructor
    intro V _ _
    exact (Set.toFinite ((m a) ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  have hOwn := own_mark_ideal_on_affine (m i) (v i) (ρ i) (hρ i)
  have hSingle : (∏ a ∈ (Finset.univ : Finset ι), (((m a).ker).comap (v i))^w a) =
      (((m i).ker).comap (v i))^w i := by
    apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
    intro a _ ha
    rw [mark_unit_of_disjoint (m a) (v i) (avoid i a ha)]
    exact one_pow _
  rw [comap_prod]
  simp only [comap_pow]
  rw [hSingle,hOwn,← ofIdealTop_pow,← Ideal.map_pow]

theorem actual_native_ordinary_marked_rees_weighted_image
    {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Y)
    {ι : Type v} [Fintype ι]
    (m : ι → (Spec (CommRingCat.of k) ⟶ Y)) [∀ i, IsClosedImmersion (m i)]
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (ρ : ∀ i, A i →ₐ[k] k)
    (hρ : ∀ i, Spec.map (CommRingCat.ofHom (ρ i).toRingHom) ≫ v i = m i)
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (m l)))
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (ρ i).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
    (W : Y.Opens) (off : W.toScheme ⟶ X) (HO : IsPullback (𝟙 W.toScheme) off W.ι p)
    (hW : ∀ i, Disjoint (Set.range W.ι) (Set.range (m i)))
    (l : ∀ i, Proj (grade (RingHom.ker (ρ i).toRingHom)) ⟶ X)
    [∀ i, IsOpenImmersion (l i)]
    (HC : ∀ i, IsPullback (Proj.toSpecCoeff (grade (RingHom.ker (ρ i).toRingHom)))
      (l i) (v i) p)
    (hCov : W ⊔ (⨆ i, (v i).opensRange) = ⊤)
    (w : ι → ℕ) :
    let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((m a).ker)^w a
    let H := K.comap p
    IsProper p ∧ IsIso (nativeStructureDirectImage p) ∧ H.map p = K ∧
      ∃ e : (pushforward p).obj H.sheaf ≅ K.sheaf,
        e.hom ≫ K.sheafι ≫ nativeStructureDirectImage p =
          (pushforward p).map H.sheafι := by
  classical
  intro K H
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ a : ι, QuasiCompact (m a) := fun a => by
    constructor
    intro V _ _
    exact (Set.toFinite ((m a) ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  let J (i : ι) : Ideal (A i) := RingHom.ker (ρ i).toRingHom
  let x (i : ι) (j : Fin 2) : A i := coord i (MvPolynomial.X j)
  have hReg (i : ι) := actual_original_marked_coordinate_regular_pair (coord i) (ρ i)
    (hKer i) (hEtale i)
  have hxJ (i : ι) : Ideal.span (Set.range (x i)) = J i := (hKer i).symm
  have hx (i : ι) (j : Fin 2) : x i j ∈ J i := by rw [← hxJ i]; exact Ideal.subset_span ⟨j,rfl⟩
  have hKW : K.comap W.ι = ⊤ := by
    change (∏ a ∈ (Finset.univ : Finset ι), ((m a).ker)^w a).comap W.ι = _
    rw [comap_prod]
    have hUnit (a : ι) : ((m a).ker).comap W.ι = ⊤ :=
      mark_unit_of_disjoint (m a) W.ι (hW a)
    simp only [comap_pow,hUnit]
    apply Finset.prod_eq_one
    intro i _
    exact one_pow _
  have hOff := HO.w.symm.trans (Category.id_comp _)
  have hHW : H.comap off = ⊤ := by
    change (K.comap p).comap off = _
    rw [← comap_comp,hOff,hKW]
  have hK (i : ι) : K.comap (v i) = ofIdealTop
      (((J i)^w i).map (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) :=
    actual_native_ordinary_weighted_ideal_own_chart m A v ρ hρ avoid w i
  have hH (i : ι) : H.comap (l i) = firstNativeExceptionalIdealSheaf (J i)^w i := by
    change (K.comap p).comap (l i) = _
    rw [← comap_comp,← (HC i).w,comap_comp,hK i]
    have hBase : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J i)))).ker =
        ofIdealTop ((J i).map (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) := by
      rw [Scheme.Hom.ker_Spec_map]
      change ofIdealTop (((Ideal.Quotient.mk (J i)).ker).map
        (Scheme.ΓSpecIso (CommRingCat.of (A i))).inv.hom) = _
      rw [Ideal.mk_ker]
    rw [Ideal.map_pow,ofIdealTop_pow,← hBase,comap_pow,firstNativeExceptionalIdealSheaf]
  exact actual_native_selected_weighted_ideal_direct_image p H K W off HO hHW hKW
    (fun i => CommRingCat.of (A i)) J x hx hxJ (fun i => (hReg i).2.2.1)
    (fun i => (hReg i).2.2.2.1) (fun i => (hReg i).2.2.2.2.1)
    (fun i => (hReg i).2.2.2.2.2) v l HC hCov w hH hK

end
end BiranII.NativeOrdinaryMarkedReesWeightedImage
