import EPI.NormalArcScalar

/-! Coefficientwise expansions respect multiplication, preserve degree bounds and lower orders, and extract the divided leading term when the old term vanishes. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {A : Arc p} {x dx y dy : K} {b c : L}

variable {u : Motion K} {df dr : R K}
open EPI.Leading

def Expansion (A : Arc p) (f df : R K) (g : R L) :=
  ∀ i, Lead A (f.coeff i) (df.coeff i) (g.coeff i)

theorem Expansion.constant (h : Lead A x dx b) : Expansion A (C x) (C dx) (C b) := by
  intro i
  simp only [C_apply,coeff_monomial]
  split
  · exact h
  exact .zero _

theorem Expansion.variable' (A : Arc p) (j : Fin 2) :
    Expansion A (MvPolynomial.X j) 0 (MvPolynomial.X j) := by
  intro i
  simp only [MvPolynomial.X,coeff_monomial,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  split
  · exact .one _
  exact .zero _

theorem Expansion.add (h : Expansion A f df g) (l : Expansion A r dr s) :
    Expansion A (f+r) (df+dr) (g+s) := by
  intro i
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (h i).add (l i)

theorem Expansion.mul (h : Expansion A f df g) (l : Expansion A r dr s) :
    Expansion A (f*r) (f*dr+r*df) (g*s) := by
  intro i
  rw [mul_comm r df,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_mul,coeff_mul,
    coeff_mul,coeff_mul,← sum_add_distrib]
  apply Lead.sum
  intro j _
  rw [mul_comm (df.coeff _)]
  exact (h _).mul (l _)

theorem Expansion.coeffs (h : Expansion A f df g) : Coeff p f g := fun i => (h i).related

theorem Expansion.degree (h : Expansion A f df g) : df.totalDegree ≤ g.totalDegree := by
  unfold totalDegree at *
  apply Finset.sup_le
  intro i m
  apply le_totalDegree
  by_contra l
  have z := h i
  rw [notMem_support_iff.mp l] at z
  exact mem_support_iff.mp m z.vanish

theorem Expansion.initial (h : Expansion A f df g) (z : top n f = 0) :
    Coeff p (top n df) (top n (A.step⁻¹ • g)) := by
  intro i
  have a := congrArg (fun q : R K => q.coeff i) z
  change (top n f).coeff i = (0 : R K).coeff i at a
  rw [top,coeff_homogeneousComponent,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at a
  rw [top,top,coeff_homogeneousComponent,coeff_homogeneousComponent]
  split
  · rename_i l
    rw [ite_eq_left l] at a
    have b := h i
    rw [a] at b
    exact b.slope
  exact .zero _

end
end EPI.Incidence.Coble.Normal
