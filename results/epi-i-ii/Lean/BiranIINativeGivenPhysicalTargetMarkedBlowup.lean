import BiranIISecondCenterDisjointIdealBaseChange
import BiranIINativeFlatMarkedBlowupTransport
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! Lift the target rational marking to the SAME supplied physical
geometric surface. The native blowup map goes from the literal lifted
center on that surface to the literal original target center. No
canonical replacement of P, assumed center equality, or assumed
Cartier proof is needed. -/
namespace BiranII.NativeGivenPhysicalTargetMarkedBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.SecondCenterDisjointIdealBaseChange
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_given_physical_target_marked_blowup
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {Y P : Scheme.{u}} (π : Y ⟶ Spec (.of k)) [IsSeparated π]
    (s : P ⟶ Spec (.of K)) (f : P ⟶ Y)
    (H : IsPullback f s π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {ι : Type v} [Finite ι] (m : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 _) (hDistinct : Function.Injective m) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    ∃ (hCart : ∀ i, ((m i).ker.comap I.blowupToBase).IsEffectiveCartier)
      (m' : ι → (Spec (.of K) ⟶ P)),
      let J : P.IdealSheafData := ⨅ i, (m' i).ker
      ∃ (hI : J = I.comap f)
        (hCart' : ∀ i, ((m' i).ker.comap J.blowupToBase).IsEffectiveCartier),
        let b := I.blowupMapOfEq hI
        (∀ i, m' i ≫ f = a ≫ m i ∧ m' i ≫ s = 𝟙 _ ∧
          IsPullback (m' i) a f (m i) ∧ IsClosedImmersion (m' i) ∧
          (m' i).ker = (m i).ker.comap f) ∧
        Pairwise (fun i j => Disjoint ((m' i).ker.support : Set P)
          ((m' j).ker.support : Set P)) ∧
        (∀ m'' : ι → (Spec (.of K) ⟶ P),
          (∀ i, m'' i ≫ f = a ≫ m i) → (∀ i, m'' i ≫ s = 𝟙 _) → m'' = m') ∧
        IsPullback J.blowupToBase b f I.blowupToBase ∧
        IsPullback b (J.blowupToBase ≫ s) (I.blowupToBase ≫ π) a ∧
        b ≫ I.blowupToBase = J.blowupToBase ≫ f ∧
        (∀ i, ((m i).ker.comap I.blowupToBase).comap b =
          (m' i).ker.comap J.blowupToBase) ∧
        (∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
          (mk (hCart i).toInvertibleSheaf) = mk (hCart' i).toInvertibleSheaf) := by
  classical
  intro a I
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i, IsClosedImmersion (m i) :=
    fun i => Scheme.Hom.isClosedImmersion_of_comp_eq_id (m i) (hbase i)
  have hSupport (i : ι) : ((m i).ker.support : Set Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i j => Disjoint ((m i).ker.support : Set Y)
      ((m j).ker.support : Set Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hx' : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    have hy' : y = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    have hPt : m i (IsLocalRing.closedPoint k) = m j (IsLocalRing.closedPoint k) := by
      simpa only [hx',hy'] using hy.symm
    let _ : IsIso (π.residueFieldMap (m i (IsLocalRing.closedPoint k))) :=
      TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section (hbase i) _
    exact hij (hDistinct (TauCeti.AlgebraicGeometry.hom_ext_of_isIso_residueFieldMap
      ((hbase i).trans (hbase j).symm) hPt))
  have hProd : I = ∏ i, (m i).ker :=
    disjoint_supported_ideal_iInf_eq_product (fun i => (m i).ker) hd
  have hCP : I.comap I.blowupToBase = ∏ i, (m i).ker.comap I.blowupToBase :=
    (congrArg (fun D : Y.IdealSheafData => D.comap I.blowupToBase) hProd).trans
      (comap_prod Finset.univ (fun i => (m i).ker) I.blowupToBase)
  have hProdCart : (∏ i, (m i).ker.comap I.blowupToBase).IsEffectiveCartier :=
    hCP ▸ I.isEffectiveCartier_comap_blowupToBase
  have hCart (i : ι) : ((m i).ker.comap I.blowupToBase).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod_iff.mp hProdCart i (Finset.mem_univ i)
  let m' (i : ι) : Spec (.of K) ⟶ P :=
    H.lift (a ≫ m i) (𝟙 _) (by rw [Category.assoc,hbase,Category.comp_id,Category.id_comp])
  have hM (i : ι) : m' i ≫ f = a ≫ m i := H.lift_fst _ _ _
  have hS (i : ι) : m' i ≫ s = 𝟙 _ := H.lift_snd _ _ _
  have hMPB (i : ι) : IsPullback (m' i) a f (m i) := by
    have hOuter : IsPullback (m' i ≫ s) a a (m i ≫ π) := by
      rw [hS,hbase]
      exact IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp,Category.comp_id]⟩
    exact IsPullback.of_right hOuter (hM i) H.flip
  have hClosed' (i : ι) : IsClosedImmersion (m' i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (hMPB i).flip inferInstance
  have hK (i : ι) : (m' i).ker = (m i).ker.comap f :=
    ker_eq_comap_of_isPullback (m i) (hMPB i)
  have hd' : Pairwise (fun i j => Disjoint ((m' i).ker.support : Set P)
      ((m' j).ker.support : Set P)) := by
    intro i j hij
    rw [hK i,hK j,Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap]
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hd hij) hx hy)
  let J : P.IdealSheafData := ⨅ i, (m' i).ker
  have hI : J = I.comap f :=
    (iInf_congr hK).trans (disjoint_supported_ideal_iInf_comap (fun i => (m i).ker) f hd).symm
  let b := I.blowupMapOfEq hI
  let _ : Flat a := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k K))
  let _ : Flat f := MorphismProperty.of_isPullback (P := @Flat) H.flip inferInstance
  have hBl : IsPullback J.blowupToBase b f I.blowupToBase :=
    I.isPullback_blowupMapOfEq_of_flat hI
  let _ : Flat b := MorphismProperty.of_isPullback (P := @Flat) hBl inferInstance
  have hB : b ≫ I.blowupToBase = J.blowupToBase ≫ f :=
    I.blowupMapOfEq_blowupToBase hI
  have hEx (i : ι) : ((m i).ker.comap I.blowupToBase).comap b =
      (m' i).ker.comap J.blowupToBase := by
    calc
      _ = (m i).ker.comap (b ≫ I.blowupToBase) := (comap_comp _ _ _).symm
      _ = (m i).ker.comap (J.blowupToBase ≫ f) :=
        congrArg (fun z => (m i).ker.comap z) hB
      _ = ((m i).ker.comap f).comap J.blowupToBase := comap_comp _ _ _
      _ = _ := congrArg (fun z : P.IdealSheafData => z.comap J.blowupToBase) (hK i).symm
  have hCart' (i : ι) : ((m' i).ker.comap J.blowupToBase).IsEffectiveCartier := by
    rw [← hEx i]
    exact (hCart i).comap b
  obtain ⟨hBl₀,hTot,_,hEx₀,hCls⟩ :=
    BiranII.NativeFlatMarkedBlowupTransport.actual_native_flat_marked_blowup_transport
      π s a f H (𝟙 Y) f (Category.comp_id f) I J hI m m' hK hCart hCart'
  refine ⟨hCart,m',hI,hCart',fun i => ⟨hM i,hS i,hMPB i,hClosed' i,hK i⟩,
    hd',?_,hBl₀,hTot,hB,hEx₀,hCls⟩
  intro m'' hm'' hs''
  funext i
  exact H.hom_ext ((hm'' i).trans (hM i).symm) ((hs'' i).trans (hS i).symm)

end
end BiranII.NativeGivenPhysicalTargetMarkedBlowup
