import BiranIIActualOriginalMarkedStagePicardGeneration

/-! Native Picard exceptional span on the exact original finite marked
blowup. A class restricting trivially to the actual off-centre open
has support precisely in the original individually labelled native
Cartier exceptional primes. This statement is independent of top
differential forms and consumes their actual off-centre comparison. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeOfficialOrdinaryMarkedExceptionalPrime
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_marked_stage_exceptional_span_of_off_center
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let V : X.Opens := (I.comap β).support.compl
    ∀ C : LineBundleClass X, LineBundleClass.pullback V.ι C = 1 →
      ∃ (hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier) (v : ι → ℤ),
        C = ∏ i, ((mk (hCart i).toInvertibleSheaf)⁻¹) ^ v i := by
  classical
  intro I X β V C hC
  let _ : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π m hbase distinct
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : IsNoetherian Y := isNoetherian_of_finiteType π
  let _ : Smooth (β ≫ π) := SmoothOfRelativeDimension.smooth 2 _
  let _ : IsNoetherian X := isNoetherian_of_finiteType (β ≫ π)
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π m hbase distinct
  have hSupp : I.support ≠ ⊤ := by
    intro h
    obtain ⟨y,hy⟩ := hOff
    change y ∉ I.support at hy
    exact hy ((congrArg (fun U : Closeds Y => y ∈ U) h).mpr
      (show y ∈ (⊤ : Closeds Y) from Set.mem_univ y))
  let _ : IsIntegral X := I.isIntegral_blowup hSupp
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fun x => by
    let _ := isRegularLocalRing_stalk_of_smooth (β ≫ π) x
    infer_instance
  let J (i : ι) : X.IdealSheafData := (m i).ker.comap β
  have hEach (i : ι) :
      ∃ (hCart : (J i).IsEffectiveCartier) (η : CodimensionOnePoint X),
        J i = vanishingIdeal (⟨closure {(η : X)},isClosed_closure⟩ : Closeds X) ∧
          (∀ ξ : CodimensionOnePoint X, (ξ : X) ∈ (J i).support ↔ ξ = η) := by
    obtain ⟨_A,_alg,_v,_ρ,_hOpen,_hρ,_eQ,_eS,_hComp,_he,_e,_H,hCart,_hInt,η,hIdeal,hSupport⟩ :=
      actual_native_official_ordinary_marked_exceptional_prime π m hbase distinct i
    exact ⟨hCart,η,hIdeal,hSupport⟩
  choose hCart η hIdeal hSupport using hEach
  let A (i : ι) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
  have hPrime (i : ι) : primeDivisorClass (η i) = A i := by
    rw [primeDivisorClass_def]
    exact congrArg Inv.inv (mk_toInvertibleSheaf_congr _ (hCart i) (hIdeal i).symm)
  have hK (i : ι) : (((m i).ker).support : Set Y) = Set.range (m i) := by
    let _ : IsClosedImmersion (m i) := isClosedImmersion_of_comp_eq_id π (m i) (hbase i)
    exact ((m i).support_ker).trans (m i).isClosedEmbedding.isClosed_range.closure_eq
  have hSuppY (y : Y) : y ∈ (I.support : Set Y) ↔ ∃ i, y ∈ (((m i).ker).support : Set Y) := by
    change y ∈ ((⨅ i, (m i).ker : Y.IdealSheafData).support : Set Y) ↔ _
    rw [marked_support π m hbase distinct]
    simp only [Set.mem_iUnion,hK]
  have hOutside (ξ : CodimensionOnePoint X) :
      (ξ : X) ∉ Set.range V.ι ↔ ∃ i : ι, ξ = η i := by
    rw [V.range_ι]
    change ¬ ((ξ : X) ∉ (I.comap β).support) ↔ _
    rw [not_not]
    constructor
    · intro hξ
      rw [support_comap] at hξ
      have hy : β ξ ∈ (I.support : Set Y) := hξ
      obtain ⟨i,hi⟩ := (hSuppY (β ξ)).mp hy
      have hx : (ξ : X) ∈ (J i).support := by
        change (ξ : X) ∈ ((m i).ker.comap β).support
        rw [support_comap]
        exact hi
      exact ⟨i,(hSupport i ξ).mp hx⟩
    · rintro ⟨i,h⟩
      have hx : (ξ : X) ∈ (J i).support := (hSupport i ξ).mpr h
      change (ξ : X) ∈ ((m i).ker.comap β).support at hx
      rw [support_comap] at hx
      have hy : β ξ ∈ (((m i).ker).support : Set Y) := hx
      rw [support_comap]
      exact (hSuppY (β ξ)).mpr ⟨i,hy⟩
  have hSet :
      {primeDivisorClass ξ | (ξ : CodimensionOnePoint X) (_ : (ξ : X) ∉ Set.range V.ι)} =
        Set.range (fun i => primeDivisorClass (η i)) := by
    ext c
    constructor
    · rintro ⟨ξ,hξ,rfl⟩
      obtain ⟨i,rfl⟩ := (hOutside ξ).mp hξ
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨η i,(hOutside (η i)).mpr ⟨i,rfl⟩,rfl⟩
  have hc' := (pullback_eq_one_iff_mem_closure_of_isOpenImmersion V.ι).mp hC
  rw [hSet,Subgroup.mem_closure_range_iff_of_fintype] at hc'
  obtain ⟨v,hv⟩ := hc'
  have hC' : C = ∏ i, A i ^ v i := by
    rw [hv]
    exact Finset.prod_congr rfl (fun i _ => congrArg (fun t => t ^ v i) (hPrime i))
  exact ⟨hCart,v,hC'⟩

end
end BiranII.JointOrdinary
