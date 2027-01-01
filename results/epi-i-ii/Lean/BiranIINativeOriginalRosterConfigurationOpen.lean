import BiranIINativeOrderedParameterDensity
import BiranIINativeOrderedRankOpenFieldReadback
import BiranIINativeAffineParameterDomain
import Mathlib.Data.Fintype.EquivFin

/-! The rank-open of the original, possibly selected, finite label roster
as an actual dense open of the original ordered configuration scheme.
No changes to original labels: the equivalence with Fin merely indexes
the genuine product, and the parameter coproduct iso preserves the
literal original chart maps and value of the same minor δ. -/
namespace BiranII.NativeOriginalRosterConfigurationOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeOrderedSchemePower BiranII.NativeAffineMarkParameterRing
open BiranII.NativeOrderedAffineParameterOpen BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedParameterDensity BiranII.NativeOrderedRankOpenFieldReadback
open BiranII.NativeParameterRosterReindex BiranII.NativeAffineParameterDomain
open scoped AlgebraicGeometry
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_roster_dense_rank_open {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Flat p] [LocallyOfFinitePresentation p] [IsSeparated p]
    {I : Type u} [Fintype I]
    (A : I → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (hD : ∀ i, IsDomain (A i)) (hFt : ∀ i, Algebra.FiniteType k (A i))
    (δ : parameterRing A) (hδ : δ ≠ 0) :
    let n := Fintype.card I
    let ι := Fintype.equivFin I
    ∃ G : (orderedPower p n).Opens,
      Dense (G : Set (orderedPower p n)) ∧
      Dense ((orderedDistinctOpen p n).ι ⁻¹' (G : Set (orderedPower p n))) ∧
      ∀ (F : Type u) [Field F] [Algebra k F]
        (t : Spec (CommRingCat.of F) ⟶ orderedPower p n)
        (_ht : t ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
        (x : Spec (CommRingCat.of F)), t x ∈ G ↔
        ∃ q : ∀ i, A i →ₐ[k] F, parameterPoint A q δ ≠ 0 ∧
          ∀ i, t ≫ orderedProjection p n (ι i) = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i := by
  classical
  intro n ι
  let a := ι.symm
  let B := A ∘ a
  let v' (i : Fin n) : Spec (CommRingCat.of (B i)) ⟶ X := v (a i)
  let _ : ∀ i : Fin n, IsOpenImmersion (v' i) :=
    fun i => inferInstanceAs (IsOpenImmersion (v (a i)))
  let _ : IsDomain (orderedParameterRing B) :=
    actual_finite_parameter_ring_domain_fin n B (fun i => hD (a i)) (fun i => hFt (a i))
  have hn (i : Fin n) : Nonempty (Spec (CommRingCat.of (B i))) := by
    let _ : IsDomain (B i) := hD (a i)
    exact ⟨(⊥ : PrimeSpectrum (B i))⟩
  let E := orderedParameterReindex A a
  let δ' := E.symm δ
  have hδ' : δ' ≠ 0 := by
    intro hz
    apply hδ
    calc
      δ = E δ' := (E.apply_symm_apply δ).symm
      _ = 0 := by rw [hz,map_zero]
  obtain ⟨e,heG,heP⟩ := actual_ordered_affine_parameter_open_iso p B v'
    (fun i => hv (a i))
  obtain ⟨G,hG,hd,hd'⟩ :=
    actual_ordered_parameter_rank_open_dense p B v' hn δ' hδ' e
  refine ⟨G,hd,hd',?_⟩
  intro F _ _ t ht x
  let D : (orderedParameterScheme B).Opens := PrimeSpectrum.basicOpen δ'
  let j : D.toScheme ⟶ orderedPower p n := D.ι ≫ e.hom ≫ (orderedChartOpen p B v').ι
  have hG' : (G : Set (orderedPower p n)) = Set.range j := hG
  have hread : t x ∈ Set.range j ↔
      ∃ q : ∀ i : Fin n, B i →ₐ[k] F, orderedParameterPoint B q δ' ≠ 0 ∧
        ∀ i, t ≫ orderedProjection p n i = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v' i :=
    actual_ordered_rank_open_field_readback p B v' e heG heP δ' t ht x
  change (t x ∈ (G : Set (orderedPower p n))) ↔ _
  have hMem : t x ∈ (G : Set (orderedPower p n)) ↔ t x ∈ Set.range j :=
    iff_of_eq (congrArg (fun S : Set (orderedPower p n) => t x ∈ S) hG')
  refine hMem.trans (hread.trans ?_)
  constructor
  · rintro ⟨q,hq,hp⟩
    obtain ⟨Q,hQ,hQδ⟩ := actual_ordered_parameterPoint_original_roster A a q δ
    refine ⟨Q,?_ ,?_⟩
    · rw [hQδ]
      exact hq
    · have ht' (j : Fin n) : t ≫ orderedProjection p n j =
          Spec.map (CommRingCat.ofHom (Q (a j)).toRingHom) ≫ v (a j) := by
        rw [hQ j]
        exact hp j
      intro i
      have hInd : a (ι i) = i := ι.symm_apply_apply i
      exact (ht' (ι i)).trans
        (congrArg (fun j : I => Spec.map (CommRingCat.ofHom (Q j).toRingHom) ≫ v j) hInd)
  · rintro ⟨Q,hQ,hp⟩
    let q (i : Fin n) : B i →ₐ[k] F := Q (a i)
    refine ⟨q,?_,?_⟩
    · have hVal := actual_ordered_parameterPoint_reindex A a Q δ'
      change parameterPoint A Q (E δ') = orderedParameterPoint B q δ' at hVal
      rw [show E δ' = δ from E.apply_symm_apply δ] at hVal
      rw [← hVal]
      exact hQ
    · intro i
      have hi := hp (a i)
      simpa only [a,v',q,Equiv.apply_symm_apply] using hi

end
end BiranII.NativeOriginalRosterConfigurationOpen
