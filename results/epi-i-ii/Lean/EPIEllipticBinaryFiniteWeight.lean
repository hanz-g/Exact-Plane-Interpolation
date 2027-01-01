import EPIEllipticBinaryAllHeights

/-! A coefficientwise convergent family remains summable after an arbitrary finite colouring by Laurent weights. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem finite_weights {ι κ : Type*} [Fintype κ] {u : ι → L₀}
    (p : Summable u) (g : ι → κ) (w : κ → L₀) :
    Summable (fun d => u d * w (g d)) := by
  have z (i : κ) : Summable (fun d => if i = g d then u d * w i else 0) := by
    apply ((p.mul_right (w i)).indicator {d | i = g d}).congr
    intro d
    simp [Set.indicator]
  apply (summable_sum (s:=Finset.univ) (fun i _ => z i)).congr
  intro d
  simp

def regular (n : ℕ) (N : ℤ) (L : P₀ˣ) (i : Fin (n+1)) (v : ℤ) (h : ℤ) :=
  atom K n ((i.val:ℤ)-N) v * (L^(v/h)).val

theorem regular_decay (a : 0 < n) (N : ℤ) (L : P₀ˣ) (i : Fin (n+1)) (h : ℤ) :
    Decay (fun d => regular n N L i d h) :=
  (atom_decay a _).weigh (fun d => (L^(d/h)).val)

end
end EPI.Elliptic.Binary
