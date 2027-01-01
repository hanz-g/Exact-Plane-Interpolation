import EPI.NormalArcCusp

/-! Transversality alone rules out the contracted sextic on the generic fibre. Adjunction then upgrades the non-strict projection bound to a strict one on every effective class. -/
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

theorem strict_iff [IsAlgClosed K] (s : ProjectionBound v) (i : Function.Injective v) :
    StrictBound v ↔ ¬Effective v J := by
  constructor
  · intro t b
    have k := (t b (by intro d;have := congrArg Prod.fst d;exact (by decide : (6:ℤ) ≠ 0) this)).1
    rw [project_J] at k
    exact (lt_irrefl (0:ℤ)) k
  intro b
  refine strict_of_components (fun a c => ?_)
  rcases s c.effective with ⟨k,h⟩|q
  · have l : norm (projection a) = 0 := by rw [h,project_multiple];simp [norm,pair]
    have u := (adjunction_null l (c.adjunction i)).2
    have r : 0 < k := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,zero_smul] at h
      exact c.nonzero h
    rw [h,Kdot,← natCast_zsmul J k,pair_scale,marked_J,pair_scale,canonical_square] at u
    rw [show k = 1 by omega,one_smul] at h
    exact (b (h ▸ c.effective)).elim
  exact q

variable [CharZero K] [IsAlgClosed K] {j : R K}

theorem no_sextic (t : ArcMotion A (site (point e)) w u) (h : Actual (site (point e)) J j)
    (q : ¬sexticLift (site (point e)) j u) : ¬Effective w J := by
  rintro ⟨_,g,l,k⟩
  have y := j_one e
  rw [h0_eq h.effective.1] at y
  obtain ⟨d,_,z⟩ := lift_one t.marks y h.mem h.nz l k
  obtain ⟨f,i,b⟩ := developed_lift t z ((sections w J).smul_mem d l)
  rw [mem_restrictTotalDegree] at i
  exact q ⟨f,i,b⟩

theorem strict [IsAlgClosed L] (t : ArcMotion A (site (point e)) w u)
    (h : Actual (site (point e)) J j) (q : ¬sexticLift (site (point e)) j u) :
    StrictBound w :=
  (strict_iff ((sample_bound e).transfer t.marks.dim)
    (t.marks.inj (sites_injective e))).mpr (no_sextic t h q)

end
end EPI.Incidence.Coble.Normal
