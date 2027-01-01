import EPI.CuspNormalize

/-! A change by one in the first order singles out one homogeneous jet. The equivalence holds for every plane degree and pair of multiplicities. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {m : ℕ} {q : R K}

def tip (a : Div) : R K →ₗ[K] (Row (ordersOf a) → K) where
  toFun u i := if i.1 = 0 then u.coeff (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val) else 0
  map_add' u v := by ext i;by_cases b : i.1 = 0 <;> simp [b]
  map_smul' c u := by ext i;by_cases b : i.1 = 0 <;> simp [b]

theorem tip_compatible (h : Coeff p f g) (a : Div) (i : Row (ordersOf a)) :
    Related p (tip a f i) (tip a g i) := by
  by_cases b : i.1 = 0
  · simpa only [tip,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left b] using
      h (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val)
  simpa only [tip,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right b] using Related.zero p

theorem tip_iff : jetMap v a f = tip a q ↔
    ∀ i : Ten, ∀ u : Fin 2 →₀ ℕ, u.degree < ordersOf a i →
    (shift (v i) f).coeff u = if i = 0 then q.coeff u else 0 := by
  constructor
  · intro r i u h
    obtain ⟨j,e⟩ := every_index u
    have b := congrFun r ⟨i,⟨u.degree,h⟩,j⟩
    change (shift (v i) f).coeff (EPI.PolynomialJet.index j.val j.rev.val) =
      if i = 0 then q.coeff (EPI.PolynomialJet.index j.val j.rev.val) else 0 at b
    rwa [e] at b
  · intro h
    funext i
    exact h i.1 (EPI.PolynomialJet.index i.2.2.val i.2.2.rev.val)
      (by rw [index_degree,BiranII.rev_total];exact i.2.1.isLt)

theorem tip_data (t : f ∈ sections v (systemClass d m n)) :
    jetMap v (systemClass d (m+1) n) f =
      tip (systemClass d (m+1) n) (top m (shift (v 0) f)) := by
  apply tip_iff.mpr
  intro i u h
  by_cases b : i = 0
  · subst i
    simp [ordersOf,systemClass] at h
    rw [ite_eq_left rfl,top,coeff_homogeneousComponent]
    split
    · rfl
    exact low (first_order t) _ (by omega)
  rw [ite_eq_right b]
  exact low (other_order t b) _ (by simpa [ordersOf,systemClass,b] using h)

theorem tip_recover (t : f ∈ ambient K d) (z : q.IsHomogeneous m)
    (l : jetMap v (systemClass d (m+1) n) f = tip (systemClass d (m+1) n) q) :
    f ∈ sections v (systemClass d m n) ∧ top m (shift (v 0) f) = q := by
  have b := tip_iff.mp l
  rw [mem_restrictTotalDegree] at t
  constructor
  · refine mem_sections.mpr ⟨by simpa only [systemClass,Int.toNat_natCast] using t,
      fun i => (marked_iff _ _ _).mpr ?_⟩
    intro x y h
    have e := b i (EPI.PolynomialJet.index x y)
    rw [index_degree] at e
    by_cases w : i = 0
    · subst i
      simp [ordersOf,systemClass] at h e
      have c := e (by omega)
      rw [← homogeneousComponent_eq_self z,coeff_homogeneousComponent,
        index_degree,ite_eq_right h.ne] at c
      exact c
    simpa [w] using e (by simpa [ordersOf,systemClass,w] using h)
  · ext u
    rw [top,← homogeneousComponent_eq_self z,coeff_homogeneousComponent,
      coeff_homogeneousComponent]
    split
    · simpa using b 0 u (by simp [ordersOf,systemClass];omega)
    rfl

end
end EPI.Incidence.Coble.Cusp
