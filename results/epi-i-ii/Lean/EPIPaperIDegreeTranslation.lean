import EPIPaperIMarkedSymbolSpace

/-! Translating the symbol variable by a plane polynomial of degree
at most the curve degree preserves every projective degree bound. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

variable {l : ℕ} {u : Coord f}

theorem degree_entry {i j : ℕ} (h : u ∈ degreeSpace f d (j*l))
    (hr : r.totalDegree ≤ l) :
    u * entry 1 (res f r) j i ∈ degreeSpace f d (i*l) := by
  by_cases e : i ≤ j
  · rw [degreeSpace] at h
    split at h
    next m =>
      obtain ⟨P,hP,rfl⟩ := h
      have de := (mem_restrictTotalDegree ..).mp hP
      have ll := Nat.mul_le_mul_right l e
      have bd := (totalDegree_pow r (j-i)).trans (Nat.mul_le_mul_left (j-i) hr)
      rw [Nat.sub_mul] at bd
      have b : totalDegree (P * r^(j-i)) ≤ d - i*l :=
        (totalDegree_mul ..).trans (by omega)
      have a : res f (P*r^(j-i)) ∈ degreeSpace f d (i*l) := by
        rw [degreeSpace,ite_eq_left (ll.trans m)]
        exact ⟨_,(mem_restrictTotalDegree ..).mpr b,rfl⟩
      have v := Submodule.smul_mem (degreeSpace f d (i*l)) (j.choose i : K) a
      change res f P * _ ∈ _
      rw [entry,one_pow,one_mul,← mul_assoc,mul_comm _ (j.choose i : Coord f)]
      simpa only [map_mul,map_pow,Nat.cast_smul_eq_nsmul,nsmul_eq_mul] using v
    next =>
      have h0 : u = 0 := by simpa using h
      rw [h0,zero_mul]
      exact Submodule.zero_mem _
  · rw [entry,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge e),Nat.cast_zero,mul_zero,mul_zero]
    exact Submodule.zero_mem _

theorem translate_bounded (hr : r.totalDegree ≤ l)
    {w : Fin (m+1) → Coord f} (h : w ∈ boundedFamily f d l m) :
    shift 1 (res f r) w ∈ boundedFamily f d l m := by
  intro i _
  apply Submodule.sum_mem
  exact fun j _ => degree_entry (h j (Set.mem_univ j)) hr

end
end EPI.Incidence.Coble.TwoWeights
