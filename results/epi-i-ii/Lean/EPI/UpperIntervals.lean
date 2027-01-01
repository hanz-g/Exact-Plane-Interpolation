import EPI.UpperCriterion
import EPI.First25

/-! The first degree above the strip, checked by a numerical criterion or by an explicit upper
minor certificate. The proposed floor is used only after checking its two square inequalities. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

open EPIShared.ActualAtSitesMatrix BiranII EPI.Sextic EPI.Roster.Five
open EPI.Roster.Direct

def good (m : ℕ) : Bool :=
  let d := 31622776602*(m+1)/10000000000-2
  let q := d/6
  let t := 2*q-m
  let h := 6*d+2*q-20*m
  let p := q+20*h-20*t
  let u := 2*h-t
  decide ((d+2)^2 ≤ 10*(m+1)^2 ∧ 10*(m+1)^2 < (d+3)^2 ∧
    m+t = 2*q ∧ 6*d+2*q = 20*m+h ∧ q+20*h = p+20*t ∧ u+t = 2*h ∧
    0 < u ∧ 2*((u+1)/2) ≤ h ∧ 19+(u+1)/2 ≤ p)

theorem from_good {m : ℕ} (g : good m = true) : At m := by
  let d := 31622776602*(m+1)/10000000000-2
  let q := d/6
  let t := 2*q-m
  let h := 6*d+2*q-20*m
  let p := q+20*h-20*t
  let u := 2*h-t
  have e : (d+2)^2 ≤ 10*(m+1)^2 ∧ 10*(m+1)^2 < (d+3)^2 ∧
      m+t = 2*q ∧ 6*d+2*q = 20*m+h ∧ q+20*h = p+20*t ∧ u+t = 2*h ∧
      0 < u ∧ 2*((u+1)/2) ≤ h ∧ 19+(u+1)/2 ≤ p := of_decide_eq_true g
  obtain ⟨a,b,c,f,k,z,u₀,h₀,p₀⟩ := e
  exact at_of_bound (d:=d) ⟨a,b⟩ (criterion (w:=d%6) (T:=t) (U:=u)
    ⟨by omega,c,f,k,by omega⟩ u₀ h₀ p₀)

def Interval (lo hi : ℕ) := ∀ m, lo ≤ m → m < hi → At m

theorem Interval.join {l m h : ℕ} (a : Interval l m) (b : Interval m h) :
    Interval l h := by
  intro j u v
  rcases lt_or_ge j m with t|t
  · exact a j u t
  exact b j t v

theorem start : Interval 0 26 := by
  obtain ⟨_,⟨p,hp⟩,g⟩ := Ten.certified_open ℚ
  intro m _ h d _
  rw [χ_pospart]
  exact (genericDim_le _ p _).trans_eq ((g p hp).2 m (by omega) d).1

def covers (lo hi : ℕ) (ms : List ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun m => good m || ms.contains m

theorem covered {ms : List ℕ} (lo hi : ℕ) (g : Checked ms)
    (b : covers lo hi ms = true) : Interval lo hi := by
  intro m x y
  have t := List.all_eq_true.mp b m (List.mem_range'_1.mpr ⟨x,by omega⟩)
  rcases Bool.or_eq_true_iff.mp t with h|h
  · exact from_good h
  exact g m (List.contains_iff_mem.mp h)

end
end EPI.Roster.Upper
