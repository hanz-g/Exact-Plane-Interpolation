import EPI.SeamGraph
import EPI.ImplicitArcs

/-! Integral coefficients descend through polynomial division by a factor with nonzero specialization. Use only the support of the generic quotient. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


def multiples (f : R K) (D : Finset Exponent) (i : D) : R K :=
  f * monomial i.val 1

theorem combination (f : R K) (D : Finset Exponent) (c : D → K) :
    ∑ i : D, c i • multiples f D i = f * Torsion.expand D c := by
  rw [Torsion.expand,mul_sum]
  simp only [multiples,← mul_smul_comm,smul_monomial,smul_eq_mul,mul_one]

theorem independent (u : f ≠ 0) (D : Finset Exponent) :
    LinearIndependent K (multiples f D) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  rw [combination] at h
  have l := expand_coeff D c i
  rw [(mul_eq_zero.mp h).resolve_left u] at l
  exact l.symm

theorem quotient_coeff (t : Coeff π f f') (u : f ≠ 0) (b : Coeff π p p')
    (h : p' = f' * q') : ∃ q : R K, p = f * q ∧ Coeff π q q' := by
  let D := q'.support
  let c : D → L := fun i => q'.coeff i.val
  have l (i : D) : Coeff π (multiples f D i) (multiples f' D i) :=
    (polynomialLink π).mul t (Coeff.monomial' π _ (.one π))
  have eq : ∑ i : D, c i • multiples f' D i = p' := by
    rw [combination,show Torsion.expand D c = q' from expand_self _,h]
  obtain ⟨k,w,v⟩ := polynomial_coordinates l (independent u D) b c eq
  rw [combination] at w
  refine ⟨Torsion.expand D k,w.symm,?_⟩
  have a : Coeff π (Torsion.expand D k) (Torsion.expand D c) :=
    (polynomialLink π).toLink.sum univ fun i _ => Coeff.monomial' π _ (v i)
  rwa [show Torsion.expand D c = q' from expand_self _] at a

theorem divides (t : Coeff π f f') (u : f ≠ 0) (b : Coeff π p p') (h : f' ∣ p') :
    f ∣ p := by
  obtain ⟨_,g⟩ := h
  obtain ⟨c,r,_⟩ := quotient_coeff t u b g
  exact ⟨c,r⟩

end
end EPI.Incidence.Coble.Deform
