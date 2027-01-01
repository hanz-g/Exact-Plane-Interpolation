import EPI.TorsionPlace

/-! A nonsingular specialized system solves in compatible coordinates by Cramer's rule. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open Matrix
variable {p : Place S K L} {ι τ : Type*} [Fintype ι]

def Entries (p : Place S K L) (A : Matrix τ ι K) (B : Matrix τ ι L) :=
  ∀ i j, Related p (A i j) (B i j)

variable [DecidableEq ι] {A : Matrix ι ι K} {B : Matrix ι ι L}

theorem Entries.det (h : Entries p A B) : Related p A.det B.det := by
  choose m s t using h
  let M := Matrix.of m
  have x : p.special.mapMatrix M = A := Matrix.ext fun i j => s i j
  have y : p.generic.mapMatrix M = B := Matrix.ext fun i j => t i j
  exact ⟨M.det,by rw [RingHom.map_det,x],by rw [RingHom.map_det,y]⟩

omit [Fintype ι] in
theorem Entries.update (h : Entries p A B) {x : ι → K} {y : ι → L}
    (t : ∀ i, Related p (x i) (y i)) (j : ι) :
    Entries p (A.updateCol j x) (B.updateCol j y) := by
  intro i k
  by_cases e : k = j
  · subst k;simpa using t i
  simpa [e] using h i k

theorem Entries.inj (h : Entries p A B) (d : A.det ≠ 0) :
    Function.Injective B.mulVec :=
  mulVec_injective_of_isUnit (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (h.det.ne d)))

def answer {F : Type*} [Field F] (M : Matrix ι ι F) (x : ι → F) : ι → F :=
  M.det⁻¹ • M.cramer x

theorem answer_spec (d : A.det ≠ 0) (x : ι → K) : A.mulVec (answer A x) = x := by
  rw [answer,mulVec_smul,mulVec_cramer,inv_smul_smul₀ d]

theorem Entries.answer (h : Entries p A B) (d : A.det ≠ 0) {x : ι → K} {y : ι → L}
    (t : ∀ i, Related p (x i) (y i)) (j : ι) :
    Related p (answer A x j) (answer B y j) := by
  rw [Torsion.answer,Torsion.answer,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    cramer_apply,cramer_apply]
  exact (h.det.inv d).mul (h.update t j).det

theorem Entries.solve (h : Entries p A B) (d : A.det ≠ 0)
    {x : ι → K} {y : ι → L} (t : ∀ i, Related p (x i) (y i)) :
    ∃ z, B.mulVec z = y ∧ ∀ i, Related p (Torsion.answer A x i) (z i) :=
  ⟨_,answer_spec (h.det.ne d) y,h.answer d t⟩

end
end EPI.Incidence.Coble.Torsion
