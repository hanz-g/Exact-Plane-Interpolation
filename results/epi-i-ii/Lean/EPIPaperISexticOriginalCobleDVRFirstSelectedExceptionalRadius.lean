import EPIPaperISexticOriginalCobleDVRSecondSelectedSections
import EPIPaperISexticOriginalCobleDVRFirstExceptionalPowerAtlas

/-! The physical selected first-family opening is the genuine standard
chart for the original multiplied Rees index s*t. Its first exceptional
principal frame is the transported chart generator, not another center. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "G" => reesAlgebra.grade J

def originalCobleDVRSelectedRadiusIndex (t : actualReesIndex J) (s : Plane K) (hs : s ≠ 0) :
    actualReesIndex J :=
  ⟨s * t.val, Ideal.mul_mem_left J s t.property.1, mul_ne_zero hs t.property.2⟩

theorem original_coble_selected_denom_is_its_radius_index
    (t : actualReesIndex J) (s : Plane K) (hs : s ≠ 0) :
    originalCobleDVRSelectedReesDenominator K v t s =
      actualReesMonomial J (originalCobleDVRSelectedRadiusIndex K v t s hs) := by
  apply Subtype.ext
  change Polynomial.C s * Polynomial.monomial 1 t.val = Polynomial.monomial 1 (s*t.val)
  exact Polynomial.C_mul_monomial

theorem original_coble_selected_radius_chart_open
    (t : actualReesIndex J) (s : Plane K) (hs : s ≠ 0) :
    (originalCobleDVRSelectedGluedAffineOpen K v t s).val =
      originalCobleDVRFirstLeft K v ''ᵁ
        nativeExceptionalPowerActualChartOpen J (originalCobleDVRSelectedRadiusIndex K v t s hs) := by
  let q := originalCobleDVRSelectedRadiusIndex K v t s hs
  let j := originalCobleDVRFirstLeft K v
  let _ : IsOpenImmersion j := originalCobleDVRSelectedFirstLeft_openImmersion K v
  have h := (ambientNativeChartArrow J q).image_top_eq_opensRange
  have h₁ : nativeExceptionalPowerActualChartOpen J q =
      Proj.basicOpen G (actualReesMonomial J q) :=
    h.trans (Proj.opensRange_awayι G (actualReesMonomial J q)
      (reesAlgebra.monomialDegreeOne_mem_grade q.property.1) Nat.one_pos)
  change j ''ᵁ Proj.basicOpen G (originalCobleDVRSelectedReesDenominator K v t s) =
    j ''ᵁ nativeExceptionalPowerActualChartOpen J q
  exact congrArg (fun W : (Proj G).Opens => j ''ᵁ W)
    ((congrArg (Proj.basicOpen G) (original_coble_selected_denom_is_its_radius_index K v t s hs)).trans h₁.symm)

theorem original_coble_first_selected_radius_regular_principal
    (t : actualReesIndex J) (s : Plane K) (hs : s ≠ 0) :
    let U := originalCobleDVRSelectedGluedAffineOpen K v t s
    ∃ u : Γ(Y,U.val), IsRegular u ∧
      (originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal U = Ideal.span (Set.singleton u) := by
  let q := originalCobleDVRSelectedRadiusIndex K v t s hs
  let U := originalCobleDVRSelectedGluedAffineOpen K v t s
  let j := originalCobleDVRFirstLeft K v
  let _ : IsOpenImmersion j := originalCobleDVRSelectedFirstLeft_openImmersion K v
  let T := nativeExceptionalPowerActualChartOpen J q
  have ha : IsAffineOpen T := by
    have h : T = (ambientNativeChartArrow J q).opensRange :=
      (ambientNativeChartArrow J q).image_top_eq_opensRange
    exact h.symm ▸ isAffineOpen_opensRange (ambientNativeChartArrow J q)
  let V : (Proj G).affineOpens := ⟨T,ha⟩
  let W : (Y).affineOpens := ⟨j ''ᵁ V.val,V.property.image_of_isOpenImmersion j⟩
  have hUW : U = W := Subtype.ext (original_coble_selected_radius_chart_open K v t s hs)
  let L := originalCobleDVRFirstMarkedExceptionalIdeal K v
  obtain ⟨hz,hZ⟩ := nativeExceptionalPower_actualOpen_regularPrincipal J q 1
  let c : Γ(Proj G,T) := (nativeExceptionalPowerActualChartReadback J q).inv
    ((algebraMap (Plane K) (actualReesChart J q) q.val)^1)
  let E := j.appIso T
  have hpow : nativeExceptionalIdealSheaf J ^ 1 = nativeExceptionalIdealSheaf J := pow_one _
  have hZ' : (nativeExceptionalIdealSheaf J).sections T = Ideal.span (Set.singleton c) :=
    (congrArg (fun D : (Proj G).IdealSheafData => D.sections T) hpow).symm.trans hZ
  have hN : (L.comap j).ideal V = Ideal.span (Set.singleton c) :=
    (congrArg (fun N : (Proj G).IdealSheafData => N.ideal V)
      (originalCobleDVRFirstMarkedExceptionalIdeal_left K v)).trans
      ((sections_eq_ideal (nativeExceptionalIdealSheaf J) V).symm.trans hZ')
  have hV : (L.ideal W).comap E.inv.hom = Ideal.span (Set.singleton c) :=
    (ideal_comap_of_isOpenImmersion L j V).symm.trans hN
  have hsE : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).surjective
  have hW : L.ideal W = Ideal.span (Set.singleton (E.inv c)) := by
    calc
      _ = ((L.ideal W).comap E.inv.hom).map E.inv.hom :=
        (Ideal.map_comap_of_surjective E.inv.hom hsE _).symm
      _ = (Ideal.span (Set.singleton c)).map E.inv.hom := congrArg (Ideal.map E.inv.hom) hV
      _ = _ := (Ideal.map_span E.inv.hom (Set.singleton c)).trans (congrArg Ideal.span Set.image_singleton)
  have hreg : IsRegular (E.inv c) := by
    apply (Commute.isRegular_iff (fun r => mul_comm (E.inv c) r)).mpr
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso E.hom).injective
    apply hz.left
    have hd : E.hom (E.inv c) = c := E.inv_hom_id_apply c
    have he := congrArg (fun x : Γ(Y,W.val) => E.hom x) hab
    rw [map_mul,map_mul,hd] at he
    exact he
  have hfinal : ∃ u : Γ(Y,W.val), IsRegular u ∧ L.ideal W = Ideal.span (Set.singleton u) :=
    ⟨E.inv c,hreg,hW⟩
  exact Eq.mpr (congrArg (fun A : (Y).affineOpens =>
    ∃ u : Γ(Y,A.val), IsRegular u ∧ L.ideal A = Ideal.span (Set.singleton u)) hUW) hfinal

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
