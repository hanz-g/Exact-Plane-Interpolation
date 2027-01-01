import EPI.TorsionColumns

/-! A full row system lifts each of its special solutions with zero residual. Only the special right inverse is chosen. The correction is obtained over the base by solving a square system. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open Matrix
variable {p : Place S K L} {ι τ : Type*} [Fintype ι] [Fintype τ]
    {A : Matrix τ ι K} {B : Matrix τ ι L}

theorem Entries.lift_kernel (h : Entries p A B) (a : Function.Surjective A.mulVec)
    {x : ι → K} (m : A.mulVec x = 0) :
    ∃ y, B.mulVec y = 0 ∧ ∀ i, Related p (x i) (y i) := by
  classical
  choose r l using fun j : τ => a (Pi.single j (1 : K))
  let C : Matrix ι τ K := Matrix.of (fun i j => r j i)
  have e : A*C = 1 := by
    ext i j
    change A.mulVec (r j) i = _
    rw [l,Matrix.one_apply,Pi.single_apply]
  choose u w using fun i j => lift_value p (C i j)
  let D : Matrix ι τ L := Matrix.of u
  have b : Entries p C D := w
  choose y s using fun i => lift_value p (x i)
  have t := h.applyVec s
  rw [m] at t
  have f : (A*C).det ≠ 0 := by rw [e,det_one]; exact one_ne_zero
  obtain ⟨z,ez,q⟩ := (h.compose b).solve f t
  have k := answer_spec f 0
  rw [e,one_mulVec] at k
  rw [e,k] at q
  refine ⟨y - D.mulVec z,by rw [mulVec_sub,mulVec_mulVec,ez,sub_self],?_⟩
  intro i
  have j := (s i).sub (b.applyVec q i)
  rwa [mulVec_zero,Pi.zero_apply,sub_zero] at j

end
end EPI.Incidence.Coble.Torsion
