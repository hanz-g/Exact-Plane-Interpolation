import EPI.MarkedSliceBlock

/-! The chart criterion for arbitrary commutative rings, including
nilpotent Artin bases. Only divisibility of the two coordinates is needed. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open Smoothing Seam
variable {A R : Type*} [CommRing A] [CommRing R]
variable {F : MvPolynomial (Fin 2) R} {d : A} {m : ℕ}

open MvPolynomial

theorem pure_power (φ : MvPolynomial (Fin 2) R →+* A)
    (eq : ∀ i, d ∣ φ (X i))
    (h : ∀ e : Fin 2 →₀ ℕ, e.degree < m → φ (C (F.coeff e)) = 0) :
    d^m ∣ φ F := by
  rw [F.as_sum,map_sum]
  apply Finset.dvd_sum
  intro e _
  rw [monomial_eq,map_mul]
  by_cases le : e.degree < m
  · rw [h e le,zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow d (Nat.le_of_not_gt le))
  rw [Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum,Finsupp.prod,map_prod]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (eq i) (e i)

theorem marked_power (φ : MvPolynomial (Fin 2) R →+* A) (u : Fin 2 → R)
    (eq : ∀ i, d ∣ φ (X i - C (u i)))
    (h : ∀ e : Fin 2 →₀ ℕ, e.degree < m → φ (C ((atPoint u F).coeff e)) = 0) :
    d^m ∣ φ F := by
  have inv : (atPoint (-u)).comp (atPoint u) = RingHom.id _ := by
    ext i
    · simp only [RingHom.comp_apply,atPoint_C,RingHom.id_apply]
    · simp only [RingHom.comp_apply,atPoint_X,map_add,atPoint_C,Pi.neg_apply,map_neg,
        neg_add_cancel_right,RingHom.id_apply]
  have p : atPoint (-u) (atPoint u F) = F := DFunLike.congr_fun inv F
  have t := pure_power (F:=atPoint u F) (φ.comp (atPoint (-u))) (d:=d) (m:=m)
    (fun i => by
      rw [RingHom.comp_apply,atPoint_X,Pi.neg_apply,map_neg,← sub_eq_add_neg]
      exact eq i)
    (fun e l => by simpa only [RingHom.comp_apply,atPoint_C] using h e l)
  rwa [RingHom.comp_apply,p] at t

end
end EPI.Incidence.Coble.TwoWeights
