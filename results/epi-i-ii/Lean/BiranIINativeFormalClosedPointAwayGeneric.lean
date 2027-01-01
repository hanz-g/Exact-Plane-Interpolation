import BiranIINativeDVRFlatGenericDense
/-! Any point of the true closed Cartesian fibre is outside the
literal generic open defined by the actual formal parameter. -/
namespace BiranII.NativeFormalClosedPointAwayGeneric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))
theorem actual_native_formal_closed_point_away_generic
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))]
    (z : ↥(CategoryTheory.Limits.pullback (X ↘ Spec (CommRingCat.of A)) c)) :
    pullback.fst (X ↘ Spec (CommRingCat.of A)) c z ∉
      X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)) := by
  let p := (X ↘ Spec (CommRingCat.of A))
  let i := pullback.fst p c
  let b := pullback.snd p c
  let τ := (Scheme.ΓSpecIso (CommRingCat.of A)).inv (PowerSeries.X : A)
  have hD : p ⁻¹ᵁ (Spec (CommRingCat.of A)).basicOpen τ =
      X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)) :=
    Scheme.preimage_basicOpen_top p τ
  intro hx
  have h := (Scheme.Hom.mem_preimage p).mp (hD.symm ▸ hx)
  have he : p (i z) = c (b z) :=
    congrArg (fun f : pullback p c ⟶ Spec (CommRingCat.of A) => f z) pullback.condition
  change p (i z) ∈ (Spec (CommRingCat.of A)).basicOpen τ at h
  rw [he,show τ = (Scheme.ΓSpecIso (CommRingCat.of A)).inv (PowerSeries.X : A) from rfl,
    basicOpen_eq_of_affine] at h
  change (PowerSeries.X : A) ∉ (c (b z)).asIdeal at h
  apply h
  change PowerSeries.constantCoeff (PowerSeries.X : A) ∈ (b z).asIdeal
  rw [PowerSeries.constantCoeff_X]
  exact Ideal.zero_mem _

end
end BiranII.NativeFormalClosedPointAwayGeneric
