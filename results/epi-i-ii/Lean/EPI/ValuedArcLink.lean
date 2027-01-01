import EPI.ValuedArcNormalize

/-! Coefficient and point specializations for arbitrary numbers of variables. In particular affine and projective derivatives specialize without a choice of chart. -/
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
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}

def Linked (π : Place A K L) (f : H n K) (g : H n L) :=
  ∃ F : MvPolynomial (Fin n) A,
    MvPolynomial.map π.special F = f ∧ MvPolynomial.map π.generic F = g

def At (π : Place A K L) (u : Fin n → K) (U : Fin n → L) :=
  ∀ i, Related π (u i) (U i)

theorem Linked.coefficient (t : Linked π f g) (i : Fin n →₀ ℕ) :
    Related π (f.coeff i) (g.coeff i) := by
  obtain ⟨F,rfl,rfl⟩ := t
  exact ⟨F.coeff i,(coeff_map ..).symm,(coeff_map ..).symm⟩

theorem Linked.fixed (π : Place A K L) (F : MvPolynomial (Fin n) A) :
    Linked π (MvPolynomial.map π.special F) (MvPolynomial.map π.generic F) :=
  ⟨F,rfl,rfl⟩

theorem of_coeff (t : Coeff π q q') : Linked π q q' := by
  obtain ⟨F,h⟩ := coefficients_base t
  refine ⟨F,?_,h⟩
  ext i
  have k := (Linked.fixed π F).coefficient i
  rw [h] at k
  exact k.unique (t i)

theorem Linked.add (t : Linked π f g) (l : Linked π r s) : Linked π (f+r) (g+s) := by
  obtain ⟨F,rfl,rfl⟩ := t
  obtain ⟨R,rfl,rfl⟩ := l
  exact ⟨F+R,map_add _ _ _,map_add _ _ _⟩

theorem Linked.mul (t : Linked π f g) (l : Linked π r s) : Linked π (f*r) (g*s) := by
  obtain ⟨F,rfl,rfl⟩ := t
  obtain ⟨R,rfl,rfl⟩ := l
  exact ⟨F*R,map_mul _ _ _,map_mul _ _ _⟩

theorem Linked.partialAt (t : Linked π f g) (i : Fin n) :
    Linked π (pderiv i f) (pderiv i g) := by
  obtain ⟨F,rfl,rfl⟩ := t
  exact ⟨pderiv i F,pderiv_map.symm,pderiv_map.symm⟩

theorem Linked.val (t : Linked π f g) (q : At π u U) : Related π (eval u f) (eval U g) := by
  obtain ⟨F,rfl,rfl⟩ := t
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [map_C,map_C,eval_C,eval_C]
    exact ⟨a,rfl,rfl⟩
  | add F G a b =>
    rw [map_add,map_add,map_add,map_add]
    exact a.add b
  | mul_X F i a =>
    simp only [map_mul,map_X,eval_X]
    exact a.mul (q i)

theorem specializes_zero {a : K} {y : L} (h : Related π a y) (r : y = 0) : a = 0 :=
  h.unique (r.symm ▸ Related.zero π)

end
end EPI.Incidence.Coble.ValuedArc
