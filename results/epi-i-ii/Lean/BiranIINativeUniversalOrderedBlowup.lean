import BiranIINativeOrderedDistinctConfiguration
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! The actual universal ordered ordinary center over the distinct
configuration scheme. The graphs are the genuine Cartesian lifts of
the actual ordered projections, with no field-point replacement.
Disjointness over an arbitrary test scheme follows from a genuine
pullback of two sections; its projections agree and its pair map
therefore factors through the diagonal, excluded by the actual open.
The product center is the literal intersection, and every labelled
exceptional factor on the literal official blowup is Cartier.
No nonflat base-change theorem or relative flatness is asserted. -/
namespace BiranII.NativeUniversalOrderedBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable {X S T : Scheme.{u}}

abbrev orderedConfigurationGround (p : X ⟶ S) (n : ℕ)
    (t : T ⟶ orderedPower p n) : T ⟶ S :=
  t ≫ orderedGround p n

abbrev orderedConfigurationAmbient (p : X ⟶ S) (n : ℕ)
    (t : T ⟶ orderedPower p n) : Scheme.{u} :=
  pullback p (orderedConfigurationGround p n t)

abbrev orderedConfigurationAmbientGround (p : X ⟶ S) (n : ℕ)
    (t : T ⟶ orderedPower p n) : orderedConfigurationAmbient p n t ⟶ T :=
  pullback.snd p (orderedConfigurationGround p n t)

abbrev orderedConfigurationAmbientOriginal (p : X ⟶ S) (n : ℕ)
    (t : T ⟶ orderedPower p n) : orderedConfigurationAmbient p n t ⟶ X :=
  pullback.fst p (orderedConfigurationGround p n t)

def orderedConfigurationSection (p : X ⟶ S) (n : ℕ)
    (t : T ⟶ orderedPower p n) (i : Fin n) :
    T ⟶ orderedConfigurationAmbient p n t :=
  pullback.lift (t ≫ orderedProjection p n i) (𝟙 T) (by
    rw [Category.assoc,orderedProjection_ground,Category.id_comp])

theorem actual_native_ordered_configuration_test_center
    (p : X ⟶ S) [IsSeparated p] (n : ℕ)
    (t : T ⟶ orderedPower p n)
    (ht : ∀ x : T, t x ∈ orderedDistinctOpen p n) :
    let Y := orderedConfigurationAmbient p n t
    let π := orderedConfigurationAmbientGround p n t
    let g := orderedConfigurationAmbientOriginal p n t
    let m (i : Fin n) := orderedConfigurationSection p n t i
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    (∀ i, m i ≫ π = 𝟙 T) ∧
    (∀ i, m i ≫ g = t ≫ orderedProjection p n i) ∧
    (∀ i, IsClosedImmersion (m i)) ∧
    Pairwise (fun i j => Disjoint ((m i).ker.support : Set Y)
      ((m j).ker.support : Set Y)) ∧
    I = ∏ i, (m i).ker ∧
    (∀ i, ((m i).ker.comap β).IsEffectiveCartier) := by
  classical
  intro Y π g m I β
  have hs (i : Fin n) : m i ≫ π = 𝟙 T := pullback.lift_snd _ _ _
  have hg (i : Fin n) : m i ≫ g = t ≫ orderedProjection p n i := pullback.lift_fst _ _ _
  let _ : IsSeparated π :=
    inferInstanceAs (IsSeparated (pullback.snd p (orderedConfigurationGround p n t)))
  have hc (i : Fin n) : IsClosedImmersion (m i) := by
    let _ : IsClosedImmersion (m i ≫ π) := by
      rw [hs i]
      infer_instance
    exact IsClosedImmersion.of_comp (m i) π
  let _ : ∀ i, IsClosedImmersion (m i) := hc
  have hSupport (i : Fin n) : ((m i).ker.support : Set Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i j => Disjoint ((m i).ker.support : Set Y)
      ((m j).ker.support : Set Y)) := by
    intro i j hne
    rw [hSupport i,hSupport j,Set.disjoint_left]
    rintro z ⟨x,hx⟩ ⟨y,hy⟩
    let c := pullback.fst (m i) (m j)
    let d := pullback.snd (m i) (m j)
    have hca : c ≫ m i = d ≫ m j := pullback.condition
    have hcd : c = d := by
      calc
        c = (c ≫ m i) ≫ π := by rw [Category.assoc,hs,Category.comp_id]
        _ = (d ≫ m j) ≫ π := congrArg (fun q => q ≫ π) hca
        _ = d := by rw [Category.assoc,hs,Category.comp_id]
    have hxRange : x ∈ Set.range (pullback.fst (m i) (m j)) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨y,hy.trans hx.symm⟩
    obtain ⟨w,hw⟩ := hxRange
    change c w = x at hw
    let u := c ≫ t
    have hProj : u ≫ orderedProjection p n i = u ≫ orderedProjection p n j := by
      calc
        u ≫ orderedProjection p n i = (c ≫ m i) ≫ g := by
          simp only [u,Category.assoc,hg]
        _ = (d ≫ m j) ≫ g := congrArg (fun q => q ≫ g) hca
        _ = u ≫ orderedProjection p n j := by
          simp only [u,Category.assoc,hg,hcd]
    have hDiag : u ≫ orderedPair p n i j =
        (u ≫ orderedProjection p n i) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp only [Category.assoc,orderedPair_fst,pullback.diagonal_fst,Category.comp_id]
      · simpa only [Category.assoc,orderedPair_snd,pullback.diagonal_snd,Category.comp_id] using hProj.symm
    have hO := ht x
    change t x ∈ (↑(⨅ a : {a : Fin n × Fin n // a.1 ≠ a.2},
      orderedPair p n a.val.1 a.val.2 ⁻¹ᵁ outsideDiagonal p) : Set _) at hO
    rw [Opens.coe_iInf,Set.mem_iInter] at hO
    have hAway := hO ⟨(i,j),hne⟩
    change orderedPair p n i j (t x) ∉ Set.range (pullback.diagonal p) at hAway
    apply hAway
    refine ⟨(u ≫ orderedProjection p n i) w,?_⟩
    have he := congrArg (fun q : pullback (m i) (m j) ⟶ pullback p p => q w) hDiag
    change orderedPair p n i j (t (c w)) =
      (pullback.diagonal p) ((u ≫ orderedProjection p n i) w) at he
    rw [hw] at he
    exact he.symm
  have hPairs : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i j => Disjoint (m i).ker.support (m j).ker.support) := by
    intro i _ j _ hij
    exact fun _ a b z hz => (Set.disjoint_left.mp (hd hij) (a hz) (b hz)).elim
  have hI : I = ∏ i, (m i).ker := by
    symm
    simpa only [Finset.mem_univ,iInf_pos] using
      prod_eq_iInf_of_pairwise_disjoint_support (I := fun i => (m i).ker) hPairs
  have hEP : I.comap β = ∏ i, (m i).ker.comap β :=
    (congrArg (fun D : Y.IdealSheafData => D.comap β) hI).trans
      (comap_prod Finset.univ (fun i => (m i).ker) β)
  have hTotalCart : (I.comap β).IsEffectiveCartier :=
    I.isEffectiveCartier_comap_blowupToBase
  have hProdCart : (∏ i, (m i).ker.comap β).IsEffectiveCartier := hEP ▸ hTotalCart
  exact ⟨hs,hg,hc,hd,hI,fun i =>
    TauCeti.isEffectiveCartier_prod_iff.mp hProdCart i (Finset.mem_univ i)⟩

theorem actual_native_ordered_universal_center
    (p : X ⟶ S) [IsSeparated p] (n : ℕ) :
    let V := orderedDistinctOpen p n
    let T := V.toScheme
    let t : T ⟶ orderedPower p n := V.ι
    let Y := orderedConfigurationAmbient p n t
    let π := orderedConfigurationAmbientGround p n t
    let g := orderedConfigurationAmbientOriginal p n t
    let m (i : Fin n) := orderedConfigurationSection p n t i
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    (∀ i, m i ≫ π = 𝟙 T) ∧
    (∀ i, m i ≫ g = t ≫ orderedProjection p n i) ∧
    (∀ i, IsClosedImmersion (m i)) ∧
    Pairwise (fun i j => Disjoint ((m i).ker.support : Set Y)
      ((m j).ker.support : Set Y)) ∧
    I = ∏ i, (m i).ker ∧
    (∀ i, ((m i).ker.comap β).IsEffectiveCartier) := by
  intro V T t
  have ht : ∀ x : T, t x ∈ orderedDistinctOpen p n := fun x => x.property
  exact actual_native_ordered_configuration_test_center p n t ht

end
end BiranII.NativeUniversalOrderedBlowup
