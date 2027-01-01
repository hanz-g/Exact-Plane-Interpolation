import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairFrame
import EPIPaperISexticOriginalCobleDVRSecondRestrictedPairPolynomial

/-! A real first-family regular pair restricts to a smaller affine
neighbourhood, retaining the actual coefficients and both regular
orders. This supplies cofinal actual conormal charts, not new abstract
pairs. All affine restrictions use the previously verified flat map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart BiranII.OriginalTauFlatPowerTransfer
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev R (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev T := OriginalCobleDVRSecondCentralPairIndex K v

private theorem left_regular_quotient_of_mem_imp {A : Type u} [CommRing A]
    (J : Ideal A) (g : A) (h : ∀ a : A,g*a∈J→a∈J) :
    IsLeftRegular (Ideal.Quotient.mk J g) := by
  intro x y e
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk J g * Ideal.Quotient.mk J a =
    Ideal.Quotient.mk J g * Ideal.Quotient.mk J b at e
  have hz : g*(a-b)∈J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_mul,map_sub,mul_sub,e,sub_self])
  exact sub_eq_zero.mp ((map_sub (Ideal.Quotient.mk J) a b).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (h _ hz)))

private theorem actual_restrict_regular_order
    {U V : (Y K v).affineOpens} (h : V≤U) (t g : R K v U)
    (hreg : ∀ a : R K v U,g*a∈Ideal.span (Set.singleton t)→a∈Ideal.span (Set.singleton t)) :
    ∀ a : R K v V,
      (originalCobleDVRSecondAffineRestriction K v h).hom g * a ∈
        Ideal.span (Set.singleton ((originalCobleDVRSecondAffineRestriction K v h).hom t)) →
      a∈Ideal.span (Set.singleton ((originalCobleDVRSecondAffineRestriction K v h).hom t)) := by
  let φ := (originalCobleDVRSecondAffineRestriction K v h).hom
  let _ : Algebra (R K v U) (R K v V) := φ.toAlgebra
  let _ : Module.Flat (R K v U) (R K v V) := originalCobleDVRSecondAffineRestriction_flat K v h
  let J := Ideal.span (Set.singleton t)
  let J' := Ideal.span (Set.singleton (φ t))
  have hJ : J.map φ=J' := by
    change (Ideal.span (Set.singleton t)).map φ=Ideal.span (Set.singleton (φ t))
    rw [Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  have hNative := flat_extension_quotient_scalar_regular (R K v V) J g
    (left_regular_quotient_of_mem_imp J g hreg)
  change IsLeftRegular (Ideal.Quotient.mk (J.map φ) (φ g)) at hNative
  rw [hJ] at hNative
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hz := (map_mul (Ideal.Quotient.mk J') (φ g) a).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  exact hNative (hz.trans (mul_zero _).symm)

/-- The two original generators restrict to the same actual pair. -/
def originalCobleDVRSecondActualConormalRestrictedPair
    (r : T K v) (V : (Y K v).affineOpens) (h : V≤r.U) (x : Y K v) (hx : x∈V.val) :
    T K v := by
  let φ := (originalCobleDVRSecondAffineRestriction K v h).hom
  let t := originalCobleDVRSecondNativeRestrictedIndex K v h x hx r.tτ
  let g := originalCobleDVRSecondNativeRestrictedIndex K v h x hx r.tg
  have hD := originalCobleDVRFirst_nonempty_affine_sections_domain K v V x hx
  have hτ : t.val=originalCobleDVRSecondAffineTau K v V := by
    have hCoeff := ConcreteCategory.congr_hom ((originalCobleDVRFirstCoefficientProjection K v).appLE_map
      (le_top : r.U.val≤(originalCobleDVRFirstCoefficientProjection K v)⁻¹ᵁ ⊤)
      (homOfLE (show V.val≤r.U.val from h)).op)
      ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv (PowerSeries.X : PowerSeries K))
    change φ r.tτ.val=originalCobleDVRSecondAffineTau K v V
    rw [r.tau_eq]
    exact hCoeff
  have hgen : I K v V=Ideal.span (insert t.val (Set.singleton g.val)) := by
    calc
      _ = (I K v r.U).map φ := (originalCobleDVRSecondCentre_restriction_eq K v h).symm
      _ = (Ideal.span (insert r.tτ.val (Set.singleton r.tg.val))).map φ :=
        congrArg (fun L : Ideal (R K v r.U) => L.map φ) r.pair
      _ = _ := by
        change (Ideal.span ({r.tτ.val,r.tg.val} : Set (R K v r.U))).map φ =
          Ideal.span ({φ r.tτ.val,φ r.tg.val} : Set (R K v V))
        rw [Ideal.map_span]
        exact congrArg Ideal.span (Set.image_pair φ r.tτ.val r.tg.val)
  exact ⟨V,t,g,hD,hτ,hgen,
    actual_restrict_regular_order K v h r.tτ.val r.tg.val r.g_regular,
    actual_restrict_regular_order K v h r.tg.val r.tτ.val r.tau_regular⟩

theorem original_Coble_DVR_second_actual_conormal_restricted_pair_open
    (r : T K v) (V : (Y K v).affineOpens) (h : V≤r.U) (x : Y K v) (hx : x∈V.val) :
    (originalCobleDVRSecondActualConormalRestrictedPair K v r V h x hx).U=V := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
