import EPI.FastContactsPlane

/-! The four and only four residual line contacts in one common chart, with independent differentials. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

theorem line_test [CharZero K] (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : K) :
    eval ![a,0] (lastPlane K F) = 0 ↔
      ∃ i, a = boundary (point e) i 0 / boundary (point e) i 1 := by
  obtain ⟨c,n,t⟩ := l.restriction (opens e) (point_solves e)
  rw [section_value,t,map_mul,map_mul,map_pow,eval_X,eval_C,cons_val_one,cons_val_zero,one_pow,one_mul]
  rw [mul_eq_zero,or_iff_right n,Image.residual,map_prod,Finset.prod_eq_zero_iff]
  simp only [mem_univ,true_and,vanishing,wedge,cons_val_zero,cons_val_one,one_mul,sub_eq_zero]
  apply exists_congr
  intro i
  exact (eq_div_iff (show boundary (point e) i 1 ≠ 0 from (opens e).line i)).symm

theorem line_contact [CharZero K] (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (z : Fin 2 → K) :
    Contact z (lastPlane K F) (X 1) ↔ ∃ i, z = lineSpot (point e) i := by
  constructor
  · intro t
    have q : z 1 = 0 := by simpa using t.on_lead
    have r : z = ![z 0,0] := by funext i;fin_cases i <;> simp [q]
    obtain ⟨i,h⟩ := (line_test e l (z 0)).mp (by rw [← r];exact t.on_base)
    exact ⟨i,r.trans (by rw [h];rfl)⟩
  rintro ⟨i,rfl⟩
  let a := boundary (point e) i 0 / boundary (point e) i 1
  have y := (line_test e l a).mpr ⟨i,rfl⟩
  refine ⟨y,by simp [lineSpot],?_⟩
  have h : eval ![a,1] (Image.trace F) = 0 := (section_value F a).symm.trans y
  have k := trace_polar (opens e) (point_solves e) l (show (![a,1] : Fin 2 → K) 1 ≠ 0 from
    one_ne_zero) h
  rw [trace_first,← section_value,← last_partial] at k
  simp [Independent,detRows,rowAt]
  exact k

end
end EPI.Incidence.Coble.FastContacts
