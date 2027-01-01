import EPI.NormalArcRealize

/-! An effective slow class on a transverse arc is automatically prime, with its prescribed ten multiplicities, over an algebraically closed generic field. -/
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

variable [CharZero K] [IsAlgClosed K] {A : Arc p}

theorem slow_class : slow = nine - canonical := by
  ext i
  · rfl
  · by_cases t : i = 0 <;> simp [slow,nine,canonical,systemClass,t]

theorem slow_k : Kdot slow = 1 := by
  simp [k_formula,slow,systemClass,Fin.sum_univ_succ]

theorem slow_projection : projection slow = nine := by
  rw [projection,slow_k,one_smul,slow_class,sub_add_cancel]

theorem slow_unique (t : MarkedPair p (site (point e)) w) (b : Effective w slow) :
    h0 w slow = 1 := by
  have m := t.dim.all_h0 slow
  rw [h0_eq (v:=site (point e)) (show 0 ≤ slow.1 by decide),slow_one e] at m
  exact le_antisymm m (h0_positive.mpr b)

theorem slow_integral (b : Effective w slow) (k : StrictBound w) : Integral w slow :=
  k.integral b (by rw [slow_projection]; exact nine_primitive)

theorem slow_equation (b : Effective w slow) (k : StrictBound w) :
    ∃ s, Actual w slow s ∧ Prime s :=
  (slow_integral b k).affine (by decide) (by
    intro u
    exact (by decide : (6:ℤ) ≠ 1) (congrArg Prod.fst u))

theorem slow_actual [IsAlgClosed L] (t : ArcMotion A (site (point e)) w u)
    (h : Actual (site (point e)) J j) (b : ¬sexticLift (site (point e)) j u)
    (l : s ∈ sections w slow) (v : s ≠ 0) : Actual w slow s ∧ Prime s := by
  have a : Effective w slow := ⟨by decide,s,l,v⟩
  obtain ⟨_,c,m⟩ := slow_equation a (strict t h b)
  exact actual_of_one (slow_unique t.marks a) c m l v

end
end EPI.Incidence.Coble.Normal
