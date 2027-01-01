module

public import EPINativeSymmetricLineWeightedCoefficients
public import EPINativeSymmetricLineQuotient

public section
/-! Filtered division by the actual distinguished line in a symmetric
algebra. The output lies in the kernel of the actual symmetric-power
projection and satisfies its full coefficient ideal-power constraints
if and only if its unique native homogeneous divisor satisfies the
orders shifted by one distinguished factor. This is the local filtered
kernel step in Paper I, using the actual quotient and actual coefficients. -/
namespace EPI.NativeSymmetricLineFilteredDivision
open CategoryTheory EPI.NativeSymmetricLineQuotient EPI.NativeSymmetricLineWeightedCoefficients
set_option autoImplicit false
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {ι : Type v}

/-- Exact filtered kernel, with unique native divisor. No dimension
count, symbolic model, or exactness of a filtered sequence is assumed. -/
theorem actual_native_symmetric_line_filtered_quotient_division
    {V W : ModuleCat.{u} R} [DecidableEq ι]
    (b : Module.Basis ι R V) (i : ι) (q : V ⟶ W)
    (hq : Function.Surjective q.hom)
    (hk : LinearMap.ker q.hom = Submodule.span R {b i})
    (J : Ideal R) (orders : ℕ → ℕ) (n : ℕ) (z : V.symmetricPower (n + 1)) :
    ((ModuleCat.symmetricPower.map q (n + 1)) z = 0 ∧
      ∀ s : Sym ι (n + 1),
        (b.symmetricAlgebraHomogeneous (n + 1)).repr z s ∈
          J ^ (orders ((s : Multiset ι).count i))) ↔
    ∃! x : V.symmetricPower n, actual_native_symmetric_line_mul b i n x = z ∧
      ∀ s : Sym ι n,
        (b.symmetricAlgebraHomogeneous n).repr x s ∈
          J ^ (orders ((s : Multiset ι).count i + 1)) := by
  have he := actual_native_symmetric_line_quotient_exact b i q hq hk n
  constructor
  · rintro ⟨hz, hw⟩
    obtain ⟨x, hx⟩ := (he.2.1 z).mp hz
    have hwx : ∀ s : Sym ι (n + 1),
        (b.symmetricAlgebraHomogeneous (n + 1)).repr
          (actual_native_symmetric_line_mul b i n x) s ∈
          J ^ (orders ((s : Multiset ι).count i)) := by
      rw [hx]
      exact hw
    refine ⟨x, ⟨hx, (actual_native_symmetric_line_mul_weighted_coeff_iff b i J orders n x).mp hwx⟩, ?_⟩
    intro y hy
    exact he.1 (hy.1.trans hx.symm)
  · rintro ⟨x, ⟨hx, hw⟩, _⟩
    refine ⟨(he.2.1 z).mpr ⟨x, hx⟩, ?_⟩
    have hwx := (actual_native_symmetric_line_mul_weighted_coeff_iff b i J orders n x).mpr hw
    rwa [hx] at hwx

end
end EPI.NativeSymmetricLineFilteredDivision
