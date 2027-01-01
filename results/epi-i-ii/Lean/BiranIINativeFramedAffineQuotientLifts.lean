import BiranIINativeEpiFinitePrincipalCover
import BiranIINativeKernelDifferenceCocycle
import BiranIINativeAffineFramedCocycleContraction
import BiranIINativeCorrectedSectionGluing

/-! On the actual integral affine open with a genuine native frame of the
kernel, sections of a native short exact row surject. This direct proof
uses finite principal local lifts, the normalized kernel cocycle,
affine partition of unity, and gluing. No derived cohomology is imported. -/
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open BiranII.NativeEpiFinitePrincipalCover BiranII.NativeKernelDifferenceCocycle
open BiranII.NativeAffineFramedCocycleContraction BiranII.NativeCorrectedSectionGluing
open scoped AlgebraicGeometry

namespace BiranII.NativeFramedAffineQuotientLifts
universe u
set_option autoImplicit false
noncomputable section

theorem actual_native_framed_integral_affine_quotient_lifts
    {X : Scheme.{u}} (S : ShortComplex X.Modules) (hE : S.Exact) [Mono S.f] [Epi S.g]
    (U : X.Opens) [IsDomain Γ(X,U)] (hU : IsAffineOpen U)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ S.X₁.restrict U.ι) :
    Function.Surjective (S.g.app U) := by
  classical
  intro s
  obtain ⟨T,a,t,ha,hspan,hCov,ht⟩ := actual_native_epi_finite_principal_lifts S.g U hU s
  let V (i : T) : X.Opens := X.basicOpen (a i)
  let j (i : T) : V i ⟶ U := homOfLE (X.basicOpen_le (a i))
  obtain ⟨c,hc,hcoc⟩ := actual_native_kernel_difference_cocycle S hE V U j s t ht
  obtain ⟨d,hd⟩ := actual_native_affine_framed_cocycle_contraction U hU e a ha hspan c hcoc
  refine actual_native_glue_corrected_section_lifts S.f S.g S.zero V U j hCov s t ht d ?_
  intro i k
  change S.X₂.presheaf.map (homOfLE (inf_le_left : V i ⊓ V k ≤ V i)).op (t i) -
      S.X₂.presheaf.map (homOfLE (inf_le_right : V i ⊓ V k ≤ V k)).op (t k) =
    S.f.app (V i ⊓ V k)
      (S.X₁.presheaf.map (homOfLE (inf_le_left : V i ⊓ V k ≤ V i)).op (d i) -
        S.X₁.presheaf.map (homOfLE (inf_le_right : V i ⊓ V k ≤ V k)).op (d k))
  exact (hc i k).symm.trans (congrArg (fun z => S.f.app (V i ⊓ V k) z) (hd i k)).symm

end
end BiranII.NativeFramedAffineQuotientLifts
