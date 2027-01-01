import EPI.SeamLabelResult

/-! Recover a univariate polynomial from its distinct roots and a scalar. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

def nodes (f : ι → A) (s : Finset ι) := ∏ i ∈ s, (X - C (f i))

theorem degree_nodes [Nontrivial A] (f : ι → A) (s : Finset ι) :
    (nodes f s).natDegree = s.card := by
  rw [nodes,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (f i))]
  simp

theorem factor [Fintype ι] (u : Function.Injective g) (d : p.natDegree ≤ Fintype.card ι)
    (z : ∀ i, p.eval (g i) = 0) :
    ∃ t : K, p = C t * nodes g univ := by
  by_cases b : p = 0
  · exact ⟨0,by simp [b]⟩
  have l : nodes g univ ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => dvd_iff_isRoot.mpr (z i))
    exact fun i _ j _ ne => isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (u.ne ne)))
  obtain ⟨h,rfl⟩ := l
  rw [natDegree_mul (left_ne_zero_of_mul b) (right_ne_zero_of_mul b),
    degree_nodes,card_univ] at d
  exact ⟨h.coeff 0,by rw [mul_comm,← eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega)]⟩

theorem step_coeff (t : A) (P : Polynomial A) (n : ℕ) :
    ((X - C t)*P).coeff (n+1) = P.coeff n - t*P.coeff (n+1) := by
  rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
end
end EPI.Incidence.Coble.NewtonFrame
