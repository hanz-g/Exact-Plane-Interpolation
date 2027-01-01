import EPIEllipticBinaryWorkedRectangle

/-! Each fibre component only needs as many moments as it has possible leading frequencies. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct

def stripOrders (h N : ℤ) (i : ℕ) : ℤ := (closedStrip h N i).card

theorem strip_injective :
    Function.Injective (readJet (stripOrders h N) (waveLinear q p e L P)) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x hx
  rw [← LinearMap.mem_ker,mem_readJet] at hx
  apply Subtype.ext
  by_contra ne
  obtain ⟨r,⟨i,v,b,t⟩,w⟩ := x.property.minimum q e ne
  obtain ⟨nz,l⟩ := order_at b P N
  have z := HahnSeries.leadingCoeff_ne_zero.mpr nz
  rw [HahnSeries.leadingCoeff_eq,l,t] at z
  exact z (on_finset (s:=closedStrip h N i) N (initialValues N P x.val r i)
    (fun _ => x.property.leading_support q p w)
    ((wave_hasSum q p e L P x).silent r i
      (fun k a => hx i k (Int.ofNat_lt.mpr a))) v)

theorem strip_extended :
    Function.Injective (readJet (stripOrders h N) (extendRows S (waveLinear q p e L P))) :=
  extend_injective S (strip_injective q p e L P)

end
end EPI.Elliptic.Binary
