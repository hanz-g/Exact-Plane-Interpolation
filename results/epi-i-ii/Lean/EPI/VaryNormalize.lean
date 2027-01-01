import EPI.VaryGradient

/-! Normalize the generic sextic by a scalar using the one-dimensional closed space. The scaled equation still restricts to zero on the moving normalization. -/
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


variable {F : H 3 K} {F' : H 3 L}

variable {u : FamilyMarks x} {v : Ten → K × K}


structure Sextic (x : Point K) (j : R K) : Prop where
  member : j ∈ sections (site x) J
  zero : atNode x j = 0

theorem generic_sextic [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (t : ChartPair π (point e) x') (s : Unpaired x') (b : Actual (site (point e)) J j) :
    ∃ j' : R L, Coeff π j j' ∧ Sextic x' j' := by
  obtain ⟨G,z⟩ := implicit_equation (t.opens (opens e)) s
  have l := (family t s).sextic z
  have c : affine G ≠ 0 := fun h => z.nonzero
    (affine_unique z.degree (isHomogeneous_zero ..) (by rw [h,map_zero]))
  have r := j_one e
  rw [h0_eq b.effective.1] at r
  obtain ⟨d,_,a⟩ := lift_one t.sites r b.mem b.nz l c
  refine ⟨_,a,(sections (site x') J).smul_mem d l,?_⟩
  have p := affine_formula x' z.degree
  rw [z.vanishes,map_zero] at p
  have v := (mul_eq_zero.mp p).resolve_left (pow_ne_zero _ (inc_ne (chart_ne _)))
  rw [smul_eq_C_mul,map_mul,v,mul_zero]

theorem Sextic.order (t : Sextic x j) : j ∈ markedIdeal (0,0) ^ 2 := by
  have l := (mem_sections.mp t.member).2 0
  rw [first_site] at l
  exact l

end
end EPI.Incidence.Coble.Deform
