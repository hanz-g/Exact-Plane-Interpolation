import EPITwoArcsJetDifference

/-! Test extension by one order on an arbitrary arc. -/
namespace EPI.Incidence.Coble.ArcDifference
open EPI.Incidence.Marked hiding X
open Transverse PowerSeries Cusp Seam Smoothing FastCurve Germ
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal MarkedSlice
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {n : ℕ} {a : Div}
variable {v : Ten → K × K} {f : Bin K}

variable {b : Ten → PowerSeries K × PowerSeries K} {z : CoeffCol a → PowerSeries K}

def Through (n : ℕ) (b : Ten → PowerSeries K × PowerSeries K) (z : CoeffCol a → PowerSeries K) :
    Prop := ∀ j, (X : PowerSeries K)^n ∣ jetRows a b z j

def Repairs (n : ℕ) (b : Ten → PowerSeries K × PowerSeries K) (z : CoeffCol a → PowerSeries K) :
    Prop := ∃ z' : CoeffCol a → PowerSeries K, (∀ i, (X : PowerSeries K)^n ∣ z i - z' i) ∧
      Through (a:=a) (n+1) b z'

theorem step {r t : PowerSeries K} (h : X^n ∣ r) :
    X^(n+1) ∣ r - X^n * t ↔ constantCoeff t = coeff n r := by
  obtain ⟨w,rfl⟩ := h
  rw [← mul_sub,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero),X_dvd_iff,
    map_sub,sub_eq_zero,scale,eq_comm]

theorem next_test (hb : reduceMarks constantCoeff b = v) (h : Through (a:=a) n b z)
    (u : CoeffCol a → PowerSeries K) :
    Through (a:=a) (n+1) b (z - (X : PowerSeries K)^n • u) ↔
      (Normal.matrix v a).mulVecLin (constantCoeff ∘ u) = coeff n ∘ jetRows a b z := by
  have e : (Normal.matrix v a).mulVecLin (constantCoeff ∘ u) = constantCoeff ∘ jetRows a b u := by
    rw [jetRows_map,hb,← jet_field]
    exact LinearMap.toMatrix'_mulVec _ _
  rw [e,funext_iff]
  unfold Through
  rw [map_sub,map_smul]
  exact forall_congr' fun j => step (h j)

theorem one_more (hb : reduceMarks constantCoeff b = v) (h : Through (a:=a) n b z) :
    Repairs (a:=a) n b z ↔ leadingClass v a n b z = 0 := by
  rw [leadingClass,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  constructor
  · rintro ⟨z',e,t⟩
    choose u hu using e
    have k : z - (X : PowerSeries K)^n • u = z' := by
      funext i
      change z i - X^n * u i = z' i
      rw [← hu,sub_sub_cancel]
    exact ⟨_,(next_test hb h u).mp (k.symm ▸ t)⟩
  · rintro ⟨u,q⟩
    let y := C ∘ u
    have e : constantCoeff ∘ y = u := by funext i; simp [y]
    refine ⟨_,fun i => ?_,(next_test hb h y).mpr (by rw [e]; exact q)⟩
    change X^n ∣ z i - (z i - X^n * y i)
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _

end
end EPI.Incidence.Coble.ArcDifference
