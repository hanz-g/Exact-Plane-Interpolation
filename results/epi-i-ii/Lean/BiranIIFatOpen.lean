import BiranIIJointLocus
import BiranIIChartJet
import BiranIICotangent
import BiranIIFatPoints

/-! A concrete possibly coincident configuration bounds nullity
    on a nonempty principal open of distinct configurations. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A U ι V : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [Fintype ι] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nonempty U]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A) (n : ι → ℕ)

theorem witness_locus (h : ∀ u, cotangentSpan T (ev u)) (x : ι → U) :
    principalOn (chartEval ev) (fun y : ι → U =>
      finrank K (fatAtMany ev C n y) ≤ finrank K (fatAtMany ev C n x)) := by
  let u : U := Classical.arbitrary U
  choose M hm _he using fun i j =>
    chart_regular T ev C u n (fun _ => 0) (finBasis K V j) ((finBasis K (Targets K n)).coord i)
  have eq (y : ι → U) : finrank K (ker (specializeRows M (chartEval ev y))) =
      finrank K (fatAtMany ev C n y) := by
    rw [specialize_basis (chartJets T ev C n y) M _ (fun i j => hm i j y),
      chart_ker_is_fat ev C T (fun v => cotangent_euler _ _ (h v))]
  obtain ⟨a,ha,hg⟩ := principal_nullity K M (chartEval ev x)
  refine ⟨a,⟨x,ha⟩,fun y hy => ?_⟩
  exact (eq y).ge.trans ((hg _ hy).trans (eq x).le)

variable [IsDomain A]

theorem witness_distinct
    (sep : ∀ a, (∀ u, ev u a = 0) → a = 0)
    (h : ∀ u, cotangentSpan T (ev u)) (x : ι → U) :
    principalOn (chartEval ev) (fun y : ι → U =>
      Function.Injective y ∧ finrank K (fatAtMany ev C n y) ≤
        finrank K (fatAtMany ev C n x)) := by
  let u : U := Classical.arbitrary U
  let q : ι → K × K := fun i => (((Fintype.equivFin ι) i).val,0)
  have hq : Function.Injective q := by
    intro i j he
    apply (Fintype.equivFin ι).injective
    exact Fin.ext (Nat.cast_injective (R := K) (congrArg Prod.fst he))
  obtain ⟨a,ha,he⟩ := joint_locus ev sep (chart_bound T ev C u n q sep hq)
    (witness_locus ev C T n h x)
  exact ⟨a,ha,fun y hy => ⟨(he y hy).1.1,(he y hy).2⟩⟩
end
end BiranII
