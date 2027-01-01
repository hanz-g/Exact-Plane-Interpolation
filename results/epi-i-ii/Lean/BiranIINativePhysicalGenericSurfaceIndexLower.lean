import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-! Genuine rigid base surface cutoff and lower index calculation.
The actual formal generic Euler equality at cutoff 2 and native H0/H1
readback are supplied by the already checked same-l theorem. No numerical
jet proof, generic rank premise or cohomological vanishing is added. -/
namespace BiranII.NativePhysicalGenericSurfaceIndexLower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k L : Type u) [Field k] [Field L]

def NativePhysicalGenericSurfaceIndexLowerData
    {Y Feta : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) (rF : Feta ⟶ Spec (CommRingCat.of L))
    (D₀ : Y.Modules) (MF : Feta.Modules) (debit : ℕ) : Prop :=
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
  let χ₂ : ℤ := ∑ q ∈ Finset.range 3, (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)
  χ₂ = (Module.finrank k Γ(D₀,⊤) : ℤ) - Module.finrank k (Cohomology D₀ 1) +
    Module.finrank k (Cohomology D₀ 2) ∧
    (Module.finrank L Γ(MF,⊤) : ℤ) - Module.finrank L (Cohomology MF 1) =
      (Module.finrank k Γ(D₀,⊤) : ℤ) - Module.finrank k (Cohomology D₀ 1) - debit ∧
    (Module.finrank k (Cohomology D₀ 2) = 0 →
      max 0 (χ₂ - debit) ≤ (Module.finrank L Γ(MF,⊤) : ℤ))

theorem actual_native_physical_generic_surface_index_lower
    {Y Xeta Feta : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of L)) (rF : Feta ⟶ Spec (CommRingCat.of L))
    (D₀ : Y.Modules) (Mη : Xeta.Modules) (MF : Feta.Modules) (debit : ℕ)
    (hEulerLow : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
      (∑ q ∈ Finset.range 2, (-1 : ℤ)^q * (Module.finrank L (Cohomology Mη q) : ℤ)) =
        (∑ q ∈ Finset.range 2, (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) - debit)
    (hEta0 : let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
      let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
      Module.finrank L (Cohomology Mη 0) = Module.finrank L Γ(MF,⊤))
    (hEta1 : let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
      let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
      Module.finrank L (Cohomology Mη 1) = Module.finrank L (Cohomology MF 1)) :
    NativePhysicalGenericSurfaceIndexLowerData k L π rF D₀ MF debit := by
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
  let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
  have hBase : Module.finrank k (Cohomology D₀ 0) = Module.finrank k Γ(D₀,⊤) :=
    (cohomologyZeroBaseLinearEquiv k Y D₀).finrank_eq
  let χ₂ : ℤ := ∑ q ∈ Finset.range 3, (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)
  have hχ : χ₂ = (Module.finrank k Γ(D₀,⊤) : ℤ) - Module.finrank k (Cohomology D₀ 1) +
      Module.finrank k (Cohomology D₀ 2) := by
    change (∑ q ∈ Finset.range 3, (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) = _
    norm_num [Finset.sum_range_succ,sub_eq_add_neg,hBase]
  have hLow : (Module.finrank L Γ(MF,⊤) : ℤ) - Module.finrank L (Cohomology MF 1) =
      (Module.finrank k Γ(D₀,⊤) : ℤ) - Module.finrank k (Cohomology D₀ 1) - debit := by
    simpa [Finset.sum_range_succ,sub_eq_add_neg,hBase,hEta0,hEta1] using hEulerLow
  refine ⟨hχ,hLow,?_⟩
  intro h2
  change max 0 (χ₂ - debit) ≤ (Module.finrank L Γ(MF,⊤) : ℤ)
  rw [hχ,h2]
  exact max_le_iff.mpr ⟨by omega,by omega⟩
end
end BiranII.NativePhysicalGenericSurfaceIndexLower
