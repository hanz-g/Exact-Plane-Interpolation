import EPI.CuspMatched

/-! The normalized tangent extends even though the normalized sextic may have a pole. The scalar restoring the generator of the old sextic system has strictly positive order. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

theorem double_linear (h : Actual v J j) :
    top 1 (shift (v 0) j) = 0 := by
  ext i
  rw [top,coeff_homogeneousComponent]
  split
  · rw [low (h.order 0).1 _ (show i.degree < 2 by omega),AddMonoidAlgebra.coeff_zero];rfl
  rw [AddMonoidAlgebra.coeff_zero];rfl

theorem scalar_vanish {d : L} (t : MarkedPair p v w) (u : Actual v J j)
    (q : Coeff p j (d • s)) (z : Coeff p ℓ (top 1 (shift (w 0) s)))
    (r : ℓ ≠ 0) : Related p 0 d := by
  obtain ⟨i,b⟩ := support_nonempty.mpr r
  have m := mem_support_iff.mp b
  have e := (q.translated t 0).top_pair 1
  rw [double_linear u,map_smul,map_smul] at e
  have a := (e i).mul ((z i).inv m)
  change Related p ((0:K) * (ℓ.coeff i)⁻¹)
    (d * (top 1 (shift (w 0) s)).coeff i * ((top 1 (shift (w 0) s)).coeff i)⁻¹) at a
  rwa [zero_mul,mul_assoc,mul_inv_cancel₀ ((z i).ne m),mul_one] at a

theorem Coupled.nz {x : Point K} (u : Coupled p x w s ℓ) : ℓ ≠ 0 := by
  intro r
  exact u.balance.normalized (by rw [r,atStart,map_zero])

theorem Coupled.integral [CharZero K] [IsAlgClosed K]
    (t : MarkedPair p (site (point e)) w)
    (u : Coupled p (point e) w s ℓ) (h : Actual (site (point e)) J j) :
    ∃ d : L, d ≠ 0 ∧ Related p 0 d ∧ Coeff p j (d • s) := by
  have a := u.tangent.ne u.nz
  have y : s ≠ 0 := fun z => a (by rw [z,map_zero,map_zero])
  obtain ⟨d,b,l⟩ := lift_one t (slow_one e) (slow_mem h) h.nz u.member y
  exact ⟨d,b,scalar_vanish t h l u.tangent u.nz,l⟩

end
end EPI.Incidence.Coble.Cusp
