import EPI.FastSmoothOpen

/-! The restriction to the old line consists of a double point at the first mark and four simple points. Its first partial detects transversality in homogeneous coordinates. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}

theorem trace_first (F : H 3 K) :
    pderiv 0 (Image.trace F) = Image.trace (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [Image.trace]
  | add f g h l => rw [map_add,map_add,h,l,map_add,map_add]
  | mul_X f i h =>
    have k : pderiv 0 (Image.trace (X i : H 3 K)) = Image.trace (pderiv 0 (X i)) := by
      fin_cases i <;>simp [Image.trace]
    rw [map_mul,pderiv_mul,h,k,pderiv_mul,map_add,map_mul,map_mul]

theorem residual_polar (o : Marked.Open x₀) (k : z 1 ≠ 0)
    (l : eval z (residual x₀) = 0) : eval z (pderiv 0 (residual x₀)) ≠ 0 := by
  rw [Image.residual,map_prod] at l
  obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp l
  rw [vanishing] at h
  have p := parallel_pair.mpr h
  have n : Image.boundary x₀ i ≠ 0 := fun r => o.line i (congrFun r 1)
  obtain ⟨c,r⟩ := p.scale n
  have a : c ≠ 0 := fun e => k (by rw [r,e,zero_smul];rfl)
  rw [r,(residual_four x₀).hom.pderiv.eval_smul]
  apply mul_ne_zero (pow_ne_zero _ a)
  have g : Pi.single (0 : Fin 2) (1 : K) = ![1,0] := by funext j;fin_cases j <;>simp
  rw [← diff_at_basis,g]
  exact residual_simple o i

theorem trace_polar [CharZero K] (o : Marked.Open x₀)
    (s : EPI.Incidence.value Marked.system x₀ = 0) (l : Equation x₀ F) (k : z 1 ≠ 0)
    (h : eval z (Image.trace F) = 0) : eval z (pderiv 0 (Image.trace F)) ≠ 0 := by
  obtain ⟨c,r,g⟩ := l.restriction o s
  rw [g,map_mul,map_pow,eval_X,map_mul,eval_C] at h
  have v := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ k))).resolve_left r
  rw [g,pderiv_mul,map_add,map_mul,map_mul,map_mul,v,mul_zero,mul_zero,zero_add,
    pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C,map_pow,eval_X]
  exact mul_ne_zero (pow_ne_zero _ k) (mul_ne_zero r (residual_polar o k v))

theorem on_origin (e : FieldOfDefinition →+* K) (l : P 1 = 0) (r : P 2 = 0) :
    OnMark (point e) P := by
  have t : P = P 0 • planePoint (site (point e) 0) := by
    rw [first_site];funext i;fin_cases i <;>simp [planePoint,l,r]
  exact ⟨_,(Parallel.of_scale t).trans (fun g => one_ne_zero (congrFun g 0)) (mark_at e 0)⟩

theorem crossing_line [CharZero K] (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (j : ¬ OnMark (point e) P) (b : eval P F = 0) (h : eval P (X 1) = 0) :
    ¬ Tangent P F (X 1) := by
  rw [eval_X] at h
  have r : P 2 ≠ 0 := fun w => j (on_origin e h w)
  have t : ![P 0,0,P 2] = P := by funext i;fin_cases i <;>simp [h]
  have u := trace_polar (z:=![P 0,P 2]) (opens e) (point_solves e) l r (by rw [trace_eval,t,b])
  rw [trace_first,trace_eval,t] at u
  intro d
  have a := d 1 0
  simp at a
  exact u a

theorem ordinary_regular [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) w₁ r₀) (l : Equation (point e) F) (h : ¬ OnMark (point e) P)
    (p : P ≠ 0) : RegularAt P F (sheets w₁) := by
  refine ⟨?_,fun q => h ((l.singular_iff (opens e) (point_solves e)).mp q),?_,
    fun a => (ordinary e s l h p a).simple⟩
  · rw [sheet_zero s.base]
    intro q
    have r := q.2 1
    simp at r
  rw [sheet_zero s.base]
  exact crossing_line e l h

end
end EPI.Incidence.Coble.FastSmooth
