import EPIEllipticMarkedCubicDisc
import EPIEllipticMarkedChartAffineBranch

/-! Equality of j over a separably closed field gives the required triangular change. The normalization only requires that the final coefficient is a unit. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries
variable {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {S : Type*} [Field S] [Algebra F S] {q p v : Fˣ} (hq : ‖(q:F)‖ < 1)
    (d : Fin 6 → S)
local notation "Wq" => WeierstrassCurve.map (tateCurveAt q hq) (algebraMap F S)
local notation "Rₛ" => PowerSeries S

omit [CharZero F] in
theorem from_j [IsSepClosed S] [(curve d).IsElliptic]
    (hl : IsUnit (d 5))
    (hj : algebraMap F S (tateCurveAt q hq).j = (curve d).j) :
    ∃ g : Axes S, (g.lead:S) = d 5 ∧ g.change • Wq = curve d := by
  have e : (Wq).j = (curve d).j := (map_j _ _).trans hj
  obtain ⟨g,hg⟩ := exists_variableChange_of_j_eq Wq (curve d) e
  exact ⟨⟨g,hl.unit⟩,hl.unit_spec,hg⟩

omit [CharZero F] in
theorem to_tate (g : Axes S) (z x y : Rₛ) (hl : (g.lead:S) = d 5)
    (he : g.change • Wq = curve d) (eq : raw (C ∘ d) z x y = 0) :
    let X := g.first z x
    let Y := g.second z x y
    Y^2*z + X*Y*z = X^3 + C (algebraMap F S (tateCurveAt q hq).a₄)*X*z^2 +
      C (algebraMap F S (tateCurveAt q hq).a₆)*z^3 := by
  have h := (g.disc Wq z x y d hl he).mpr eq
  simpa only [form, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    tateCurveAt_a₁, tateCurveAt_a₂, tateCurveAt_a₃, map_zero,map_one,
    zero_mul,one_mul,add_zero,sub_eq_zero] using h

end
end EPI.Elliptic.MarkedCubic
