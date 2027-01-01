import BiranIICollide

/-! Componentwise comparison gives maximal rank for fat points. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V Z U ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K V] [FiniteDimensional K Z]

def sizeComparable (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z) : Prop :=
  (∀ j, outerSize F j ≤ innerSize J j) ∨ (∀ j, innerSize J j ≤ outerSize F j)

theorem cost_exact (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)
    {s : ℕ} (hs : exhausted F J s) (hc : sizeComparable F J) :
    collisionCost F J s = finrank K V - finrank K Z := by
  rcases hc with h|h
  · have g := Finset.sum_le_sum (s := Finset.range s) (fun j _ => h j)
    obtain ⟨a,b⟩ := exhaust_totals F J hs
    rw [a,b] at g
    rw [collisionCost,Nat.sub_eq_zero_of_le g]
    exact Finset.sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (h i))
  · have g := filter_over F J hs.2 (fun j _ => h j)
    rw [hs.1,finrank_bot,zero_add] at g
    unfold collisionCost
    omega

variable [CharZero K] [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A]
  [Fintype ι] (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A)
  (u : U) (n : ι → ℕ) (p : ι → K × K)

theorem comparable_collision (h : Function.Injective C)
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0) (ht : ∀ z, cotangentSpan T (ev z))
    (hp : Function.Injective p)
    (hc : sizeComparable (chartSymbol T ev C u) (layerAt n p)) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      finrank K (fatAtMany ev C n x) = finrank K V - jetLength n) := by
  obtain ⟨s,hs,P,hP,hx⟩ := all_degree_collision ev C T u n p h sep ht hp
  refine ⟨P,hP,fun x g => ⟨(hx x g).1,?_⟩⟩
  have r := (hx x g).2
  rw [cost_exact _ _ hs hc,target_dimension] at r
  apply le_antisymm r
  rw [← chart_ker_is_fat ev C T (fun z => cotangent_euler _ _ (ht z))]
  have a := (chartJets T ev C n x).finrank_range_add_finrank_ker
  have b := (range (chartJets T ev C n x)).finrank_le
  rw [target_dimension] at b
  omega
end
end BiranII
