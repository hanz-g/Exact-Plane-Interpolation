import EPI.NormalArcChoice

/-! When the other nine points are fixed, every correction term is already in the one-dimensional old slow system. Its contribution to the tangent line vanishes. -/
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

variable {σ : PowerSeries K →+* L}

variable {u : Motion K} {x dx : K} {h : Function.Injective σ}
open EPIShared.ActualAtSitesMatrix Module

variable {j ℓ : R K} {F : H 3 K}

theorem correction_mem (t : FixedNine u) (b : Actual v J j) (c : slowCorrection v j f u) :
    f ∈ sections v slow := by
  refine mem_sections.mpr ⟨by have l := c.1;rw [mem_restrictTotalDegree] at l;exact l,fun i => ?_⟩
  have k := c.2 i
  change f + directional j (u i) ∈ _ at k
  by_cases d : i = 0
  · subst i
    have y := Submodule.sub_mem _ k (velocity_one (u 0) (b.order 0).1)
    rwa [add_sub_cancel_right] at y
  rwa [t i d,map_zero,add_zero] at k

theorem j_to_slow (v : Ten → K × K) : sections v J ≤ sections v slow := by
  intro j h
  obtain ⟨d,k⟩ := mem_sections.mp h
  refine mem_sections.mpr ⟨d,fun i => Ideal.pow_le_pow_right ?_ (k i)⟩
  by_cases t : i = 0 <;> simp [J,ordersOf,slow,systemClass,t]

variable [CharZero K] [IsAlgClosed K]

theorem slow_eq (b : Actual (site (point e)) J j) :
    sections (site (point e)) slow = sections (site (point e)) J := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (j_to_slow _)
  rw [slow_one e]
  have l := h0_positive.mpr b.effective
  rwa [h0_eq b.effective.1] at l

theorem correct_gradient (t : FixedNine u) (b : Actual (site (point e)) J j)
    (c : slowCorrection (site (point e)) j f u) :
    gradient (site (point e)) (derivative j f u) = initialLine (site (point e)) j u := by
  have q := correction_mem t b c
  rw [slow_eq b] at q
  have r := lower_zero ((mem_sections.mp q).2 0) (show 1 < 2 by decide)
  rw [gradient,derivative,map_add,map_add,r,zero_add,initialLine]

theorem initial_transverse (t : FixedNine u) (b : Actual (site (point e)) J j)
    (q : Balanced (point e) (initialLine (site (point e)) j u)) :
    ¬sexticLift (site (point e)) j u := by
  rintro ⟨f,r,k⟩
  have c : slowCorrection (site (point e)) j f u := by
    refine ⟨by rw [mem_restrictTotalDegree];exact r,fun i => Ideal.pow_le_pow_right ?_ (k i)⟩
    by_cases d : i = 0 <;> simp [ordersOf,slow,systemClass,d]
  apply q.normalized
  rw [← correct_gradient t b c,gradient,derivative,lower_zero (k 0) (by decide : 1 < 2),
    atStart,map_zero]

end
end EPI.Incidence.Coble.Normal
