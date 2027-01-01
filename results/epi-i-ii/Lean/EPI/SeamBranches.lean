import EPI.SeamSeed

/-! The two branch evaluations at the distinguished node. A homogeneous form in their joint kernel has a canonical quadratic factor. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

def crossing (x : Point K) : R K :=
  vanishAt ![16,1] * vanishAt ![x 4,0]

theorem crossing_form (x : Point K) : (crossing x).IsHomogeneous 2 :=
  (linear_vanish _).mul (linear_vanish _)

theorem start_end (o : Marked.Open x) :
    eval ![x 4, 0] (vanishAt ![16,1]) ≠ 0 := by
  simpa [vanishAt] using (show x 4 ≠ 0 from o.top)

theorem start_zero (a : f.IsHomogeneous 1) (l : atStart f = 0)
    (h : atEnd x f = 0) (o : Marked.Open x) : f = 0 := by
  obtain ⟨t,q,rfl⟩ := Torsion.point_factor (d:=0) (w:=![16,1])
    ⟨1,one_ne_zero⟩ a l
  rw [atEnd,map_mul] at h
  rw [constant_zero q ((mul_eq_zero.mp h).resolve_left (start_end o)),mul_zero]

theorem crossing_factor (o : Marked.Open x) (a : f.IsHomogeneous (n+2))
    (l : atStart f = 0) (h : atEnd x f = 0) :
    ∃ g : R K, g.IsHomogeneous n ∧ f = crossing x * g := by
  obtain ⟨t,q,rfl⟩ := Torsion.point_factor (d:=n+1) (w:=![16,1])
    ⟨1,one_ne_zero⟩ a l
  rw [atEnd,map_mul] at h
  obtain ⟨g,b,rfl⟩ := Torsion.point_factor (w:=![x 4,0]) ⟨0,o.top⟩ q
    ((mul_eq_zero.mp h).resolve_left (start_end o))
  exact ⟨g,b,(mul_assoc _ _ _).symm⟩

theorem kernel_factor (o : Marked.Open x) (a : j.IsHomogeneous 2) (b : j ≠ 0)
    (l : atStart j = 0) (h : atEnd x j = 0)
    (t : f.IsHomogeneous (n+2)) (u : atStart f = 0) (v : atEnd x f = 0) :
    ∃ g : R K, g.IsHomogeneous n ∧ f = j*g := by
  obtain ⟨r,q,z⟩ := crossing_factor (n:=0) o a l h
  obtain ⟨s,p,hf⟩ := crossing_factor o t u v
  rw [constant q] at z
  have c : r.coeff 0 ≠ 0 := fun w => b (by rw [z,w,map_zero,mul_zero])
  refine ⟨_,p.C_mul (r.coeff 0)⁻¹,?_⟩
  rw [hf,z,mul_assoc,← mul_assoc (C _),← map_mul,mul_inv_cancel₀ c,map_one,one_mul]

end
end EPI.Incidence.Coble.Seam
