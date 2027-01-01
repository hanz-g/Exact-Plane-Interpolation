import EPI.SeamNodeLocalIntegral

/-! The affine chart where the last plane coordinate is one covers all four line contacts, even when the first plane coordinate vanishes. -/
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

def lastPlane (A : Type*) [CommRing A] : MvPolynomial (Fin 3) A →+* Bin A :=
  eval₂Hom C ![X 0,X 1,1]

theorem last_C (c : A) : lastPlane A (C c) = C c := eval₂Hom_C ..

theorem last_X (k : Fin 3) :
    lastPlane A (X k) = (![X 0,X 1,1] : Fin 3 → Bin A) k := eval₂Hom_X' ..

theorem map_last (σ : A →+* B) (f : MvPolynomial (Fin 3) A) :
    MvPolynomial.map σ (lastPlane A f) = lastPlane B (MvPolynomial.map σ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [last_C,map_C,map_C,last_C]
  | add f g l k => rw [map_add,map_add,l,k,map_add,map_add]
  | mul_X f j h =>
    rw [map_mul,map_mul,h,map_mul,map_X,map_mul,last_X,last_X]
    fin_cases j <;> simp

theorem last_link (l : Linked π F G) : Linked π (lastPlane K F) (lastPlane L G) := by
  obtain ⟨f,rfl,rfl⟩ := l
  exact ⟨lastPlane A f,map_last _ _,map_last _ _⟩

theorem last_eval (F : H 3 K) (z : Fin 2 → K) :
    eval z (lastPlane K F) = eval ![z 0,z 1,1] F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [last_C,eval_C,eval_C]
  | add f g h j => rw [map_add,map_add,h,j,map_add]
  | mul_X f j h =>
    rw [map_mul,map_mul,h,map_mul,eval_X,last_X]
    fin_cases j <;> simp

theorem last_partial (F : H 3 K) :
    pderiv 0 (lastPlane K F) = lastPlane K (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [last_C,pderiv_C,pderiv_C,map_zero]
  | add f g h j => rw [map_add,map_add,h,j,map_add,map_add]
  | mul_X f j h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,map_add,map_mul,map_mul,last_X]
    fin_cases j <;> simp

theorem section_value (F : H 3 K) (a : K) :
    eval ![a,0] (lastPlane K F) = eval ![a,1] (Image.trace F) := by
  rw [last_eval,trace_eval]
  rfl

def lineSpot (x : Point K) (k : Fin 4) : Fin 2 → K :=
  ![boundary x k 0 / boundary x k 1,0]

theorem separate_line (o : Marked.Open x₀) : Function.Injective (lineSpot x₀) := by
  intro i j b
  have d : boundary x₀ i 0 / boundary x₀ i 1 = boundary x₀ j 0 / boundary x₀ j 1 :=
    congrFun b 0
  have u : boundary x₀ i 1 ≠ 0 := o.line i
  have v : boundary x₀ j 1 ≠ 0 := o.line j
  rw [div_eq_div_iff u v] at d
  by_contra t
  apply (boundary_sep o).distinct i j t
  unfold wedge
  linear_combination d

end
end EPI.Incidence.Coble.FastContacts
