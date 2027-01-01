import EPIIIndependentLaurentMonomialSubstitution

namespace EPI.Polar.IndependentLaurent.Literal
open EPI.Polar.IndependentLaurent Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {K I J : Type*} [CommRing K]

/-- Literal independent rate and formal variables with a common label:
Z_j is substituted by t_(label j) times δ_(label j)^(cost j). -/
theorem literal_laurent_nested_coefficient
    (P : MvPolynomial J (MvPowerSeries I K))
    (label : J → I) (cost : J → ℕ) (a b : I →₀ ℕ) :
    MvPowerSeries.coeff b ((MvPolynomial.aeval (fun j =>
      MvPolynomial.monomial (Finsupp.single (label j) 1)
        (MvPowerSeries.monomial (Finsupp.single (label j) (cost j)) 1)) P).coeff a) =
      ∑ d ∈ P.support,
        if (∑ j ∈ d.support, d j • Finsupp.single (label j) 1) = a then
          if (∑ j ∈ d.support, d j • Finsupp.single (label j) (cost j)) ≤ b then
            MvPowerSeries.coeff
              (b - ∑ j ∈ d.support, d j • Finsupp.single (label j) (cost j))
              (P.coeff d)
          else 0
        else 0 :=
  nested_coefficient P (fun j => Finsupp.single (label j) 1)
    (fun j => Finsupp.single (label j) (cost j)) a b

end
end EPI.Polar.IndependentLaurent.Literal
