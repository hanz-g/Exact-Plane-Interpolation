import EPIPaperISexticOriginalCobleDVRShiftedRadialCoordinates

/-! The exact normalized moving radial coefficient on the already
identified selected affine open generates the actual first exceptional
ideal. The factor removed is the square of the true separator unit. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

private theorem same_affine_open_ideal_map_inv {X : Scheme.{u}} (L : X.IdealSheafData)
    {A B : X.affineOpens} (h : A = B) :
    (L.ideal B).map (eqToIso (congrArg (fun U : X.affineOpens => Γ(X,U.val)) h)).inv.hom =
      L.ideal A := by
  subst B
  change (L.ideal A).map (RingHom.id Γ(X,A.val)) = L.ideal A
  exact Ideal.map_id (L.ideal A)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "p" => originalCobleDVRMarkedArc K v
local notation "J" => center p
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "G" => reesAlgebra.grade J

theorem original_Coble_actual_shifted_radius_generates_first_exceptional (i : Fin 10) (c : K) :
    (originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal (originalCobleDVRShiftedRadialOpen K v i c) =
      Ideal.span (Set.singleton (originalCobleDVRShiftedRadialU K v i c)) := by
  let U := originalCobleDVRShiftedRadialOpen K v i c
  let w := originalCobleDVRShiftedRadialPolynomial K v i c
  let q := originalCobleDVRShiftedRadialChartIndex K v i c
  let t := originalCobleDVRShiftedRadialIndex K v i c
  let s := separator p i
  let j := originalCobleDVRFirstLeft K v
  let _ : IsOpenImmersion j := originalCobleDVRSelectedFirstLeft_openImmersion K v
  let T := nativeExceptionalPowerActualChartOpen J q
  let B := CommRingCat.of (actualReesChart J q)
  let ψ : Plane K →+* B := algebraMap (Plane K) B
  let P := nativeExceptionalPowerActualChartReadback J q
  let L := originalCobleDVRFirstMarkedExceptionalIdeal K v
  have ht : T = (ambientNativeChartArrow J q).opensRange :=
    (ambientNativeChartArrow J q).image_top_eq_opensRange
  let V : (Proj G).affineOpens := ⟨T,ht.symm ▸ isAffineOpen_opensRange (ambientNativeChartArrow J q)⟩
  let W : (Y).affineOpens := ⟨j ''ᵁ V.val,V.property.image_of_isOpenImmersion j⟩
  let S := j.appIso T
  have hUW : U = W := Subtype.ext (original_coble_selected_radius_chart_open K v t s
    (original_coble_DVR_actual_separator_nonzero K v i))
  let D : Γ(Y,U.val) ≅ Γ(Y,W.val) := eqToIso (congrArg (fun A : (Y).affineOpens => Γ(Y,A.val)) hUW)
  let E := originalCobleDVRShiftedRadialSectionsIso K v i c
  have hq : q.val = s*t.val := rfl
  have hqw : q.val = s*(s*w) := rfl
  have hP : nativeChartPowerIdeal J q 1 = Ideal.span (Set.singleton (ψ q.val)) := by
    change (J ^ 1).map (algebraMap (Plane K) (actualReesChart J q)) =
      Ideal.span (Set.singleton (algebraMap (Plane K) (actualReesChart J q) q.val))
    exact (actualReesChart_power_principal J q 1).trans
      (congrArg (fun x : actualReesChart J q => Ideal.span (Set.singleton x)) (pow_one _))
  have hZ : (nativeExceptionalIdealSheaf J).sections T = Ideal.span (Set.singleton (P.inv (ψ q.val))) := by
    have hp := nativeExceptionalPower_actualOpen_sections J q 1
    rw [pow_one, hP, Ideal.map_span] at hp
    exact hp.trans (congrArg Ideal.span (Set.image_singleton :
      P.inv.hom '' Set.singleton (ψ q.val) = Set.singleton (P.inv (ψ q.val))))
  have hV : (L.comap j).ideal V = Ideal.span (Set.singleton (P.inv (ψ q.val))) :=
    (congrArg (fun I : (Proj G).IdealSheafData => I.ideal V)
      (originalCobleDVRFirstMarkedExceptionalIdeal_left K v)).trans
      ((sections_eq_ideal (nativeExceptionalIdealSheaf J) V).symm.trans hZ)
  have hW : L.ideal W = Ideal.span (Set.singleton (S.inv (P.inv (ψ q.val)))) := by
    have hx := (ideal_comap_of_isOpenImmersion L j V).symm.trans hV
    have hs : Function.Surjective S.inv.hom := (ConcreteCategory.bijective_of_isIso S.inv).surjective
    calc
      _ = ((L.ideal W).comap S.inv.hom).map S.inv.hom :=
        (Ideal.map_comap_of_surjective S.inv.hom hs _).symm
      _ = (Ideal.span (Set.singleton (P.inv (ψ q.val)))).map S.inv.hom :=
        congrArg (Ideal.map S.inv.hom) hx
      _ = _ := (Ideal.map_span S.inv.hom _).trans (congrArg Ideal.span Set.image_singleton)
  have hF : L.ideal U = Ideal.span (Set.singleton (E.inv (ψ q.val))) := by
    calc
      _ = (L.ideal W).map D.inv.hom := (same_affine_open_ideal_map_inv L hUW).symm
      _ = (Ideal.span (Set.singleton (S.inv (P.inv (ψ q.val))))).map D.inv.hom :=
        congrArg (Ideal.map D.inv.hom) hW
      _ = Ideal.span (Set.singleton (D.inv (S.inv (P.inv (ψ q.val))))) :=
        (Ideal.map_span D.inv.hom _).trans (congrArg Ideal.span Set.image_singleton)
      _ = _ := rfl
  have hu : IsUnit (E.inv (ψ s)) :=
    (rees_chart_coefficient_factor_isUnit J q t s hq).map E.inv.hom
  have hscalar : E.inv (ψ q.val) = (E.inv (ψ s))^2 * originalCobleDVRShiftedRadialU K v i c := by
    calc
      _ = E.inv (ψ (s*(s*w))) := congrArg (fun f : Plane K => E.inv (ψ f)) hqw
      _ = _ := by
        change E.inv (ψ (s*(s*w))) = (E.inv (ψ s))^2 * E.inv (ψ w)
        simp only [map_mul,pow_two]
        ac_rfl
  exact hF.trans ((congrArg (fun u : Γ(Y,U.val) => Ideal.span (Set.singleton u)) hscalar).trans
    (Ideal.span_singleton_mul_left_unit (hu.pow 2) _))

theorem original_Coble_actual_shifted_radius_isRegular (i : Fin 10) (c : K) :
    IsRegular (originalCobleDVRShiftedRadialU K v i c) := by
  let U := originalCobleDVRShiftedRadialOpen K v i c
  let u := originalCobleDVRShiftedRadialU K v i c
  obtain ⟨r,hr,hJ⟩ := original_coble_first_selected_radius_regular_principal K v
    (originalCobleDVRShiftedRadialIndex K v i c) (separator p i)
      (original_coble_DVR_actual_separator_nonzero K v i)
  have hrm : r ∈ Ideal.span (Set.singleton u) := by
    rw [← original_Coble_actual_shifted_radius_generates_first_exceptional K v i c]
    rw [hJ]
    exact Ideal.mem_span_singleton_self r
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hrm
  have hh : IsRegular (u*b) := hb ▸ hr
  exact hh.of_mul_left

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
