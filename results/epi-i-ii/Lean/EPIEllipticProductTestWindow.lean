import EPIEllipticProductTestTruncatedPencil
import EPIEllipticScalarUnitDisc

/-! Change local coordinate and frame before taking the finite quotient. The order test gives the dimension directly, including in an arbitrary common overfield. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open PowerSeries LinearMap Module TateLine
open scoped TensorProduct Classical Pointwise
variable {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ}
    {U W : Submodule K (PowerSeries K)}

variable (S : Type*) [Field S] [Algebra K S]

def window (r : ℕ) (φ : PowerSeries S →ₐ[S] PowerSeries S) (t : PowerSeries S)
    (U : Submodule K (PowerSeries K)) : Submodule S (JetRing S r) :=
  (extendedLine S U).map
    ((project S r).toLinearMap.comp (((LinearMap.mul S _ t).comp φ.toLinearMap)))

theorem window_rank {φ : PowerSeries S →ₐ[S] PowerSeries S}
    (h : φ X ∣ X) {t : PowerSeries S} (v : IsUnit t)
    (F : V →ₗ[K] PowerSeries K) (w : ∀ x, X^r ∣ F x → x = 0) :
    finrank S (window S r φ t (LinearMap.range F)) = finrank K V := by
  unfold window
  rw [← extendedMap_range,← LinearMap.range_comp,← Module.finrank_baseChange (R:=S) (S:=K)]
  apply LinearMap.finrank_range_of_inj
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change project S r (t * φ (extendedMap S F z)) = 0 at hz
  exact extendedMap_faithful F w z (Scalar.pull_order (φ:=φ.toRingHom) h
    (v.dvd_mul_left.mp ((project_zero _).mp hz)))

theorem window_plain (U : Submodule K (PowerSeries K)) :
    window S r (AlgHom.id S _) 1 U = slice S r U := by
  have k : ((LinearMap.mul S (PowerSeries S) 1).comp
      (AlgHom.id S (PowerSeries S)).toLinearMap) = LinearMap.id := by
    ext1 x
    exact one_mul x
  rw [window,k,comp_id,slice]

theorem slice_rank (F : V →ₗ[K] PowerSeries K) (w : ∀ x, X^r ∣ F x → x = 0) :
    finrank S (slice S r (LinearMap.range F)) = finrank K V := by
  rw [← window_plain]
  exact window_rank S (dvd_refl _) isUnit_one F w

end
end EPI.Elliptic.ProductTest
