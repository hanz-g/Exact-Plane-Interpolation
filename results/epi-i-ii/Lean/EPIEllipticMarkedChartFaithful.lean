import EPIEllipticMarkedChartFullChart

/-! A degree bound on an algebraic line gives uniqueness of the partner after base change, change of parameter and arbitrary unit scaling. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}
variable {K : Type*} [Field K] [Algebra K S] {r : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] {φ : PowerSeries S →ₐ[S] PowerSeries S}
    {R T Z : Submodule K (PowerSeries K)}
open TateLine

theorem chart_separated (u : φ X ∣ X) (v : IsUnit t) (f : W →ₗ[K] PowerSeries K)
    (h : ∀ x, X^11 ∣ f x → x = 0) : SeparatedAt (chart φ t (LinearMap.range f)) := by
  intro y hy g
  obtain ⟨a,j,rfl⟩ := chart_member.mp hy
  rw [← extendedMap_range] at j
  obtain ⟨x,rfl⟩ := j
  have l := (project_zero _).mp g
  have e := extendedMap_faithful f h x (Scalar.pull_order (φ:=φ.toRingHom) u (v.dvd_mul_left.mp l))
  rw [e,map_zero,map_zero,mul_zero]

theorem full_rank (S : Type*) [Field S] [Algebra K S] (f : W →ₗ[K] PowerSeries K)
    (h : ∀ x, X^r ∣ f x → x = 0) :
    finrank S (extendedLine S (LinearMap.range f)) = finrank K W := by
  rw [← extendedMap_range,← Module.finrank_baseChange (R:=S) (S:=K)]
  apply LinearMap.finrank_range_of_inj
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  exact extendedMap_faithful f h z (by rw [hz];exact dvd_zero _)

theorem SeparatedAt.sub (h : SeparatedAt A) (k : B ≤ A) : SeparatedAt B :=
  fun x l => h x (k l)

end
end EPI.Elliptic.MarkedChart
