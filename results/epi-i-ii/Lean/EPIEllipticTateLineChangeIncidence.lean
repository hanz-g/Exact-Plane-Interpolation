import EPIEllipticBinaryExtendPeriod

/-! Incidences persist on a ramified copy. Injectivity both preserves and reflects the orbit of infinity. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
variable {L : Type*} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
variable {f : K →+* L} (hf : Continuous f)
variable {S R : Type*} [Field S] [Field R] [Algebra K S] [Algebra L R]
    (g : S →+* R)
    (comm : ∀ x, g (algebraMap K S x) = algebraMap L R (f x))


omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [CompleteSpace L] [IsUltrametricDist L] in
theorem orbit_embedding (f : K →+* L) (q u : Kˣ) :
    Units.map f.toMonoidHom u ∈ Subgroup.zpowers (Units.map f.toMonoidHom q) ↔ u ∈ Subgroup.zpowers q := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,Units.ext (f.injective ?_)⟩
    have e : Units.map f.toMonoidHom (q^n) = Units.map f.toMonoidHom u := by rw [map_zpow];exact h
    exact congrArg Units.val e
  rintro ⟨n,rfl⟩
  exact ⟨n,(map_zpow _ _ _).symm⟩

include hq hf comm in
omit [IsUltrametricDist K] [CharZero K] [CompleteSpace L] [IsUltrametricDist L] in
theorem incident_base {a b d : S} (k : Incident q u a b d) :
    Incident (Units.map f.toMonoidHom q) (Units.map f.toMonoidHom u) (g a) (g b) (g d) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [k.1 ((orbit_embedding _ _ _).mp h),map_zero]
  have l := congrArg g (k.2 (mt (orbit_embedding f q u).mpr h))
  rwa [map_add,map_add,map_mul,map_mul,comm,comm,map_zero,
    map_tateUniformizationX f hf q u hq,map_tateUniformizationY f hf q u hq] at l

end
end EPI.Elliptic.TateLine
