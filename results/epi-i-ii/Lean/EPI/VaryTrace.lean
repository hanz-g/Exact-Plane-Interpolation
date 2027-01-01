import EPI.VaryBranch
import EPI.VaryIntegral

/-! Factor the restriction of a positive layer at the moving marked curve. The residual binary form has degree twenty-two, independent of the layer. -/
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


theorem FamilyMarks.residual (t : FamilyMarks x) (h : F.IsHomogeneous d)
    (l : affine F ∈ sections (site x) (systemClass d m n)) {r : ℕ}
    (z : 6*d = (2*m+18*n)+r) :
    ∃ q : H 2 K, q.IsHomogeneous r ∧ pull x F = axis K ^ m * finite x ^ n * q := by
  obtain ⟨s,b⟩ := axis_divides _ h l
  obtain ⟨q,j⟩ := t.divide h l b
  rw [j,← mul_assoc] at b
  have y := pull_hom x h
  rw [z,b] at y
  exact ⟨_,homogeneous_quotient (((axis_form K).pow m).mul ((finite_hom _).pow n))
    (mul_ne_zero (pow_ne_zero _ (axis_nonzero _)) (pow_ne_zero _ (finite_ne _))) y,b⟩

theorem FamilyMarks.planar (t : FamilyMarks x)
    (b : f ∈ sections (site x) (Seam.layer (n+1) 1)) :
    ∃ p, Planar x (n+1) f p ∧ p.IsHomogeneous 22 := by
  obtain ⟨F,h,q⟩ := form_of_mem (d:=6*(n+1)+1) (m:=1) (n:=2*(n+1)-1) b
  obtain ⟨p,k,r⟩ := t.residual (m:=1) (n:=2*(n+1)-1) (r:=22) h
    (q.symm ▸ b) (by omega)
  refine ⟨p,⟨b,F,h,q,?_⟩,k⟩
  rw [r,pow_one,← pow_mul,show 2*(n+1)-1=2*n+1 by omega,
    show 2*(n+1)=2*n+1+1 by omega,pow_succ _ (2*n+1)]
  ring

end
end EPI.Incidence.Coble.Deform
