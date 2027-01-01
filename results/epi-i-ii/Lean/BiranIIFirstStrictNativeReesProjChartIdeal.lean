import BiranIIFirstStrictNativeReesAwayKernel
import BiranIIFirstStrictNativeReesProjInclusion
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Schematic restriction of the genuine strict Rees Proj inclusion on
the original marked degree-one away charts. These are the same
parameter-ratio cut ideals used by the previously checked original
first-family strict-surface image, not alternate affine models. -/
namespace BiranII.FirstStrictNativeReesProjChartIdeal
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial reesAlgebra
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesDegreeKernel
open BiranII.FirstStrictNativeReesAwayKernel BiranII.FirstStrictNativeReesProjInclusion
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]
local notation "J" m:arg => (originalFirstStrictPolynomialCentre m)
local notation "G" m:arg => (grade (J m))
local notation "H" m:arg => (grade m)

theorem actual_original_first_strict_rees_proj_chart_cartesian (m : Ideal A)
    (z : reesAlgebra (J m)) (hz : z ∈ (G m) 1) :
    let f := originalFirstStrictReesSpecialize m
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map f z)))
      (Proj.awayι (H m) (f z) (Graded.map_mem f hz) Nat.one_pos)
      (Proj.awayι (G m) z hz Nat.one_pos) (originalFirstStrictReesProjInclusion m) := by
  intro f
  let h := actual_original_first_strict_rees_irrelevant m
  change IsPullback (Spec.map (CommRingCat.ofHom (Away.map f z)))
    (Proj.awayι (H m) (f z) (Graded.map_mem f hz) Nat.one_pos)
    (Proj.awayι (G m) z hz Nat.one_pos) (Proj.map f h)
  apply IsOpenImmersion.isPullback
  · exact Proj.awayι_comp_map f h Nat.one_pos z hz
  · rw [Proj.opensRange_awayι,Proj.opensRange_awayι]
    exact Proj.map_preimage_basicOpen f h z

private theorem kernel_comap_of_chart_pullback
    {P Q U V : Scheme.{u}} (j : Q ⟶ V) [IsClosedImmersion j]
    (β : U ⟶ V) (ell : P ⟶ U) (w : P ⟶ Q)
    (hPB : IsPullback ell w β j) :
    j.ker.comap β = ell.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j β,
    ← hPB.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]

private theorem spec_kernel_eq_quotient_kernel
    {C D : Type u} [CommRing C] [CommRing D] (r : C →+* D)
    (I : Ideal C) (h : RingHom.ker r = I) :
    (Spec.map (CommRingCat.ofHom r)).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker := by
  rw [Scheme.Hom.ker_Spec_map,Scheme.Hom.ker_Spec_map]
  change Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker r).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom) =
    Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker (Ideal.Quotient.mk I)).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom)
  rw [Ideal.mk_ker,h]

theorem actual_original_first_strict_rees_proj_chart_ideal (m : Ideal A)
    (z : reesAlgebra (J m)) (hz : z ∈ (G m) 1) :
    (originalFirstStrictReesProjInclusion m).ker.comap (Proj.awayι (G m) z hz Nat.one_pos) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {originalFirstStrictParameterRatio m z hz})))).ker := by
  let f : G m →+*ᵍ H m := originalFirstStrictReesSpecialize m
  let j : Proj (H m) ⟶ Proj (G m) := originalFirstStrictReesProjInclusion m
  let β : Spec (CommRingCat.of (Away (G m) z)) ⟶ Proj (G m) :=
    Proj.awayι (G m) z hz Nat.one_pos
  let r : Away (G m) z →+* Away (H m) (f z) := Away.map f z
  let ell := Spec.map (CommRingCat.ofHom r)
  let w := Proj.awayι (H m) (f z) (Graded.map_mem f hz) Nat.one_pos
  let I : Ideal (Away (G m) z) := Ideal.span {originalFirstStrictParameterRatio m z hz}
  let _ : IsClosedImmersion j := actual_original_first_strict_rees_proj_closed m
  have Hc : IsPullback ell w β j := actual_original_first_strict_rees_proj_chart_cartesian m z hz
  have hK : RingHom.ker r = I := actual_original_first_strict_rees_away_kernel m z hz
  exact (kernel_comap_of_chart_pullback j β ell w Hc).trans
    (spec_kernel_eq_quotient_kernel r I hK)

end
end BiranII.FirstStrictNativeReesProjChartIdeal
