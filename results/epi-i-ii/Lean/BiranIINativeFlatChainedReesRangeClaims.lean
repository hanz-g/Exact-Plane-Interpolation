import BiranIIOriginalFirstMarkedRangeFlatReesHZero
import BiranIIOriginalFirstMarkedRangeFlatReesHigherZero

/-! Exact same original ideal through two actual flat coefficient maps.
Only ring-level typed equalities are used to transport the two native
cohomology claims, before any dependent Rees scheme conversion. -/
namespace BiranII.NativeFlatChainedReesRangeClaims
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstMarkedFlatReesHZero BiranII.OriginalFirstMarkedFlatReesAcyclic
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_flat_chained_rees_range_claims
    {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
    (K : Ideal B) (c : B →+* C) (hc : c.Flat) (r : C →+* D) (hr : r.Flat)
    (h0 : ∀ (s : B →+* D), s.Flat → NativeMarkedRangeReesHZeroClaim D (K.map s))
    (hZ : ∀ (s : B →+* D), s.Flat → NativeMarkedRangeReesHigherZeroClaim D (K.map s)) :
    NativeMarkedRangeReesHZeroClaim D ((K.map c).map r) ∧
      NativeMarkedRangeReesHigherZeroClaim D ((K.map c).map r) := by
  let s : B →+* D := r.comp c
  have hs : s.Flat := RingHom.Flat.comp (f := c) (g := r) hc hr
  have hK : K.map s = (K.map c).map r :=
    (Ideal.map_map (I := K) c r).symm
  have h01 : NativeMarkedRangeReesHZeroClaim D (K.map s) := h0 s hs
  have hZ1 : NativeMarkedRangeReesHigherZeroClaim D (K.map s) := hZ s hs
  exact ⟨Eq.mp (congrArg (NativeMarkedRangeReesHZeroClaim D) hK) h01,
    Eq.mp (congrArg (NativeMarkedRangeReesHigherZeroClaim D) hK) hZ1⟩

end
end BiranII.NativeFlatChainedReesRangeClaims
