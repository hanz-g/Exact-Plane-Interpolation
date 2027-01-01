import EPI.AsymptoticCharts
import EPI.QuartetClassify

/-! Recover the actual integer input on a sorted quartet. Strict excess gives the triangle inequality. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]

theorem for_diagrams (u : J ⊕ I → K × K) (f : I → Cluster K) (hp : Function.Injective u)
    {Q : Set (Input J I)} (c : IsCompact Q)
    (h : ∀ x ∈ Q, DegreeCase x ∧ Neighborhood u f (transform x))
    (L : Type*) [Field L] [CharZero L] :
    ∃ M : ℝ, ∀ (n : J → ℕ) (q : I → Cluster K), unit (totalWeight n q) ∈ Q →
      M ≤ radius (totalWeight n q) → Simultaneous L (totalWeight n q) := by
  choose a b d using realize_all u f
  let p := fun s : (J → ℕ) × (I → Diagram) => a s.2
  obtain ⟨M,H⟩ := compact_family L (q:=p) (n:=Prod.fst) hp (fun s => d s.2) c h
  refine ⟨M,fun n q => ?_⟩
  let s := (n,fun i => (q i).v)
  have e : totalWeight s.1 (p s) = totalWeight n q := by
    funext l
    rcases l with j|⟨i,k⟩
    · rfl
    · simp only [totalWeight,p,b]
      rfl
  simpa only [e] using H s

variable (m : Labels J I → ℕ)

def block (m : Labels J I → ℕ) (i : I) (k : Fin 4) := m (.inr (i,k))

def Ordered : Prop := ∀ i, Antitone (block m i)

omit [Fintype J] [Fintype I] in
theorem triangle (y : Input J I) (i : I) :
    excess (transform y) i ≤
      y (.inr (i,1)) + y (.inr (i,2)) + y (.inr (i,3)) - y (.inr (i,0)) := by
  let a := y (.inr (i,0))
  let b := y (.inr (i,1))
  let c := y (.inr (i,2))
  let d := y (.inr (i,3))
  simp [excess,transform,hadamard,spread]
  linarith [le_abs_self (a+b-c-d),le_abs_self (a+c-b-d),le_abs_self (a+d-b-c)]

theorem balanced (i : I) (h : 0 < excess (transform (unit m)) i)
    (hr : 0 < radius m) :
    block m i 0 < block m i 1 + block m i 2 + block m i 3 := by
  have t := h.trans_le (triangle _ _)
  simp only [unit,ray,← add_div,← sub_div] at t
  rw [lt_div_iff₀ hr,zero_mul,sub_pos] at t
  unfold block
  exact_mod_cast t

omit [Fintype I] [Fintype J] in
theorem diagram_of_sorted (y : Fin 4 → ℕ) (j : Antitone y)
    (e : y 0 < y 1+y 2+y 3) : ∃ v : Diagram, v.w = y := by
  have a : y 1 ≤ y 0 := j (by decide)
  have b : y 2 ≤ y 1 := j (by decide)
  have c : y 3 ≤ y 2 := j (by decide)
  obtain ⟨v,h⟩ := Diagram.from_weights (y 0) (y 1) (y 2) (y 3)
    (decide (y 1 + y 2 ≤ y 0 + y 3)) (by omega) (by omega)
    (by simp only [decide_eq_true_eq]; split <;> omega) (by omega)
  obtain ⟨u,r,t,k,_⟩ := h
  refine ⟨v,?_⟩
  funext i
  fin_cases i <;> simp [Diagram.w,weights,u,r,t,k]

omit [CharZero K] in
theorem realize_sorted (f : I → Cluster K) (h : Ordered m)
    (g : ∀ i, 0 < excess (transform (unit m)) i)
    (hr : 0 < radius m) :
    ∃ q : I → Cluster K, totalWeight (fun j => m (.inl j)) q = m := by
  choose v e using fun i => diagram_of_sorted _ (h i) (balanced m i (g i) hr)
  refine ⟨fun i => { f i with v := v i },?_⟩
  funext l
  rcases l with j|⟨i,k⟩
  · rfl
  · exact congrFun (e i) k

end
end EPI.Quartet.Asymptotic
