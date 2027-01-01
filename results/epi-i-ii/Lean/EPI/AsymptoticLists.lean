import EPI.AsymptoticBudget

/-! All clipped and shifted lists on a fixed marked plane, uniformly for bounded changes. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J A : Type*} [Field K] [CharZero K] [Fintype J] [Fintype I]
  {u : J ⊕ I → K × K} {f : I → Cluster K} {x : Input J I} {l : Filter A}
  {n : A → J → ℕ} {q : A → I → Cluster K} {R : A → ℝ}

theorem all_near (e : ∀ i, agrees u f (q i))
    (a : Tendsto (fun i => ray (R i) (vector (n i) (plain (q i)))) l (𝓝 x))
    (b : Tendsto R l atTop) (y : countSq x = 1) (h : Neighborhood u f x) :
    ∀ᶠ i in l, ∀ (m : J → ℕ) (w : I → Orders),
      close (vector (n i) (plain (q i))) (vector m w) 2 → PlaneNef m (q i) w (retain I) u := by
  let V (i : A) := {v : (J → ℕ) × (I → Orders) //
    close (vector (n i) (plain (q i))) (vector v.1 v.2) 2}
  have H : ∀ᶠ i in l, ∀ v : V i, PlaneNef v.val.1 (q i) v.val.2 (retain I) u := by
    apply eventually_each (fun i => ⟨(n i,plain (q i)),by intro j; simp⟩)
    intro v
    have j := perturbed (t:=fun i => vector (v i).val.1 (v i).val.2) a b
      (c:=2) (fun i => (v i).property)
    have t := unit_limit j b y
    filter_upwards [t.eventually self_mem_nhdsWithin,t.eventually h] with i g g'
    exact plane u f _ (e i) _ _ g g'
  exact H.mono fun _ y m w j => y ⟨(m,w),j⟩

theorem all_tests (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K)
    (h : ∀ (m : J → ℕ) (w : I → Orders),
      close (vector n (plain q)) (vector m w) 2 → PlaneNef m q w (retain I) u) :
    Lists q (NefPair u n q (retain I)) := by
  have both (X Y : Finset (Odd q)) (S : Finset (Even q)) :
      NefPair u n q (retain I) (orderAt q X Y S) := by
    have b := changed n q X Y S
    refine ⟨h _ _ ?_,h _ _ (changed_both n q _ b)⟩
    intro i
    obtain ⟨x,y⟩ := b i
    omega
  exact ⟨fun X S => both X ∅ S,fun Y T => both ∅ Y T⟩

structure DegreeCase (x : Input J I) : Prop where
  sphere : countSq x = 1
  positive : ∀ i, 0 < excess (transform x) i
  margin : kappa (transform x) + 2 < ∑ i, excess (transform x) i

theorem DegreeCase.cost_lt (y : DegreeCase x) : cost (transform x) < 1 := by
  linarith [y.margin,budget_eq (transform x)]

end
end EPI.Quartet.Asymptotic
