import EPIEllipticBinaryAlgebraicFrame

/-! An explicit 8330-coordinate isomorphism for the second slow degree, with no restriction on the multiplier. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

theorem alternating_orders (i : ℕ) :
    chartOrders exampleDivisor 195 i = if Even i then 43 else 42 := by
  rw [chart_orders_odd _ _ (by rw [example_x];norm_num) (by decide),example_x]
  simp only [Int.even_iff,Nat.even_iff]
  split_ifs <;> omega

theorem alternating_example (τ : Torus K exampleDivisor) (S : Type*) [Field S] [Algebra L₀ S] :
    Function.Bijective (readJet (fun i => if Even i then (43:ℤ) else 42)
      (baseSpan τ S 195).subtype) ∧
    Fintype.card (Index 195 (fun i => if Even i then (43:ℤ) else 42)) = 8330 := by
  rw [← funext alternating_orders]
  have h : 0 < (195:ℤ)-2*(numbers exampleDivisor).x := by rw [example_x];norm_num
  have z : RegularPeriod τ 195 := fun v => ((by decide : ¬Even 195) v).elim
  refine ⟨germ_bijective τ (by decide) h z,?_⟩
  unfold chartOrders
  rw [example_x,squareOrders,ite_eq_left (by decide)]
  have a := strip_card (n:=195) (N:=((195:ℕ):ℤ)-55) (h:=((195:ℕ):ℤ)-2*55) (by norm_num) (by decide)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [a]
  decide

end
end EPI.Elliptic.Binary
