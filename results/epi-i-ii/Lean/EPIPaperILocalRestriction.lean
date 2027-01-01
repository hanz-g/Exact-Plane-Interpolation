import EPIPaperILocalSymbol
import EPIPaperIOrdinaryFamily

/-! Reading the common restricted sections in a completed local ring preserves a lower bound on their quotient rank. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

variable {H : Type*} [AddCommGroup H] [Module K H]
    {J : Type*} [AddCommGroup J] [Module K J] {i : H →ₗ[K] J}

theorem faithful_rank (h : Function.Injective i) (V : Submodule K H) :
    finrank K (V.map i) = finrank K V := by
  rw [← LinearMap.range_domRestrict]
  exact finrank_range_of_inj (fun _ _ e => Subtype.ext (h e))

theorem faithful_quotient (h : Function.Injective i) (U Y : Submodule K H)
    [FiniteDimensional K U] (T : Submodule K J) (g : Y.map i ≤ T) :
    finrank K ((U.map i).map T.mkQ) ≤ finrank K (U.map Y.mkQ) := by
  have z : (U ⊓ Y : Submodule K H).map i ≤ U.map i ⊓ T :=
    le_inf (Submodule.map_mono inf_le_left) ((Submodule.map_mono inf_le_right).trans g)
  have w := Submodule.finrank_mono z
  rw [faithful_rank h] at w
  have m := Motion.quotient_dimension (U.map i) T
  rw [faithful_rank h] at m
  have n := Motion.quotient_dimension U Y
  omega

open PowerSeries
variable {R : Type*} [CommRing R] [Algebra K R]

theorem local_jets (r : PowerSeries K) (a e : ℕ) (T : Submodule K (Binary K))
    (ρ : R →ₐ[K] PowerSeries K) (U : Submodule K R) :
    (U.map ρ.toLinearMap).map ((Binary.frame r a T).jets e) =
    U.map (sectionJets ρ e) := by
  rw [← Submodule.map_comp]
  rfl

end
end EPI.MovingZero
