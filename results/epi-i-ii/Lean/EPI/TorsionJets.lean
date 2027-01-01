import EPI.TorsionTop

/-! Full jet maps and the freedom of the top homogeneous term in every higher degree. A primitive null class with one section supplies the required starting surjectivity. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

open EPIShared.ActualAtSitesMatrix

def Full (v : Ten → K × K) (b : Div) :=
  Function.Surjective (BiranII.atSites (ordersOf b) v (b.1.toNat+1))

theorem full_of_one (l : 0 ≤ a.1) (e : ∀ i, 0 ≤ a.2 i)
    (j : norm a = 0) (k : Kdot a = 0) (h : h0 v a = 1) : Full v a := by
  have t := cost_exact a e
  rw [norm_formula] at j
  rw [k_formula] at k
  have q := cast_tri (a.1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg l] at q
  rw [h0_eq l,sections,system_dimension] at h
  have n : BiranII.tri (a.1.toNat+1) = BiranII.jetLength (ordersOf a) + 1 := by
    have c : (a.1+1)*(a.1+1+1) = a.1^2+3*a.1+2 := by ring
    omega
  exact BiranII.space_onto _ _ _ (by omega) (by rw [BiranII.planeExact,h,n];omega)

theorem full_zero (v : Ten → K × K) : Full v 0 :=
  full_of_one le_rfl (fun _ => le_rfl) (by simp [norm,pair]) (by simp [Kdot,pair]) (h0_zero v)

theorem full_primitive [IsAlgClosed K] (s : ProjectionBound v) (i : Function.Injective v)
    (u : Primitive a) (h : h0 v a = 1) : Full v a := by
  obtain ⟨f,g,_⟩ := u.equation s i
  exact full_of_one u.degree.le g.positive u.square u.orth h

theorem Full.increase (h : Full v a) (l : a.2 = b.2) (d : a.1 ≤ b.1) :
    Full v b :=
  EPI.Orders.lower_onto (fun j => by simp [ordersOf,l]) v (by omega) h

theorem Full.realize (h : Full v a) (e : a.1.toNat < n) (q : g.IsHomogeneous n) :
    ∃ u, u.totalDegree ≤ n ∧
      (∀ i, u ∈ markedIdeal (v i) ^ ordersOf a i) ∧ top n u = g := by
  have l : Function.Surjective (BiranII.atSites (ordersOf a) v n) :=
    EPI.Orders.lower_onto le_rfl v e h
  have t : Function.Surjective (BiranII.atSites (ordersOf a) v (n+1)) :=
    EPI.Orders.lower_onto le_rfl v (Nat.le_succ n) l
  have m := (BiranII.atSites (ordersOf a) v n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr l,finrank_top,BiranII.target_dimension,
    BiranII.lower_dimension] at m
  rw [← EPI.Leading.mem_symbol, EPI.Leading.full (planeExact_of_surjective l)
    (planeExact_of_surjective t) (by omega)]
  exact q

end
end EPI.Incidence.Coble.Torsion
