import EPI.ValuedArcExtension

/-! Normalize every geometric projective point and compare any two scales. The second branch of the comparison has strictly vanishing residue. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}

def Normalizes (π : Place A K L) :=
  ∀ {n : ℕ} (z : Fin n → L), z ≠ 0 → ∃ (c : L) (w : Fin n → K),
    c ≠ 0 ∧ w ≠ 0 ∧ ∀ i, Related π (w i) (c*z i)

theorem Model.normalize (m : Model K) : Normalizes m.place := by
  intro n z q
  obtain ⟨k,l⟩ := Function.ne_iff.mp q
  obtain ⟨i,w,b⟩ := common_pivot m.V z k l univ
  choose x h using fun j => b j (mem_univ j)
  have u : x i = 1 := by
    apply m.V.subtype_injective
    apply mul_right_cancel₀ w
    rw [map_one,one_mul]
    exact h i
  refine ⟨(z i)⁻¹,m.reduce ∘ x,inv_ne_zero w,?_,fun j => ⟨x j,rfl,?_⟩⟩
  · intro e
    have a : m.reduce (x i) = 0 := congrFun e i
    rw [u,map_one] at a
    exact one_ne_zero a
  change algebraMap m.V _ (x j) = _
  rw [← h j,mul_left_comm,inv_mul_cancel₀ w,mul_one]

theorem compare (m : Normalizes π) (t : y ≠ 0) (x : L) :
    (∃ u, Related π u (x/y)) ∨ (x ≠ 0 ∧ Related π 0 (y/x)) := by
  let z : Fin 2 → L := ![x,y]
  have l : z ≠ 0 := fun h => t (congrFun h 1)
  obtain ⟨c,w,h,u,d⟩ := m z l
  have a : Related π (w 0) (c*x) := d 0
  have b : Related π (w 1) (c*y) := d 1
  by_cases k : w 1 = 0
  · have n : w 0 ≠ 0 := fun g => u (funext fun i => by fin_cases i <;> assumption)
    have m := (a.ne n)
    have e := b.mul (a.inv n)
    rw [k,zero_mul,← div_eq_mul_inv,mul_div_mul_left _ _ h] at e
    exact .inr ⟨right_ne_zero_of_mul m,e⟩
  have e := a.mul (b.inv k)
  rw [← div_eq_mul_inv (c*x),mul_div_mul_left _ _ h] at e
  exact .inl ⟨_,e⟩

end
end EPI.Incidence.Coble.ValuedArc
