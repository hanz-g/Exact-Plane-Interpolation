import EPIEllipticMarkedCubicInfinityTest
import EPIEllipticMarkedCubicOldResidualLine
import EPIEllipticMarkedCubicJetBridge

/-! Two zero values in the input net identify the origin of the old jet chart without any use of the generic cubic equation. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]
variable {u x y : R}
variable {p : OldJets (K := K) u x y}
open PowerSeries
variable {δ : Fin 6 → PowerSeries K}




theorem OldJets.Chart.forced_origin (c : p.Chart δ)
    {ξ : K} {Z U V : PowerSeries K} (u₀ : ξ ≠ 0)
    (s : c.ruling.Specializes ξ Z U V) (z₀ : Z = 0) (x₀ : U = 0) :
    ξ = p.origin := by
  obtain ⟨d,h,t,_⟩ := s
  rw [z₀,x₀,mul_zero,sub_zero,map_zero] at t
  have a : value p.X ξ 1 = 0 := (mul_eq_zero.mp t.symm).resolve_left h
  simpa only [u₀,one_ne_zero,false_or,mul_one] using (p.zeros ξ 1).mp a

end
end EPI.Elliptic.MarkedCubic
