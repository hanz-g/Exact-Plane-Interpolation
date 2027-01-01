import BiranIIOriginalFirstCenterRelativeProper
import BiranIINativeBezoutFlatRees

/-! The original first glued family itself is flat over the actual parameter line; the marked Rees pieces are flat over k[τ] by the true native ground-flat Rees lemma, the off-center pieces by the original product projection. -/
namespace BiranII.OriginalFirstRelativeFamilyFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterOffRestrictions
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeBase
open BiranII.OriginalFirstCenterRelativeMixedSquare
open BiranII.OriginalFirstCenterRelativeSourceDiagram reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w}
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))

variable [Finite ι]
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns))
open BiranII.OriginalFirstCenterRelativeGlued BiranII.SecondRelativeReesProperCore

open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.NativeBezoutFlatRees BiranII.NativeBezoutFlatInjections BiranII.OriginalSurfaceAffineLabel

local notation "Db" => (originalFirstGlueCoverDirected (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
theorem actual_original_first_relative_family_flat :
    Flat Pu := by
  let f := originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let q : Xb ⟶ Spec (CommRingCat.of (Polynomial k)) :=
    pullback.snd π (originalParameterProjection k)
  let _ : Flat π := inferInstance
  let _ : Flat q := inferInstanceAs (Flat (pullback.snd π (originalParameterProjection k)))
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := originalFirstRelativeGluingData
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
    (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  have H : Flat (f ≫ q) := by
    let _ : IsZariskiLocalAtSource (@Flat.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    refine (IsZariskiLocalAtSource.iff_of_openCover d.cover).mpr ?_
    intro a
    let j := originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a
    let pA := originalFirstReesComponent (π := π) (A := A) (v := v) (hv := hv) (I := I) a
    have hCart := actual_original_first_glued_chart_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
      (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a
    have hArrow : j ≫ f = pA ≫ a.baseOpen.ι := hCart.w.symm
    have hApp : Flat (pA ≫ a.baseOpen.ι ≫ q) := by
      rcases a with ⟨i | O⟩
      · let J : Ideal (Polynomial (A i)) :=
          originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)
        let fac := originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
        let j₀ := originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i)
        let coeff := Polynomial.mapRingHom (algebraMap k (A i))
        let ρ := originalSurfaceAffinePointCoeff (v := v i) (p := p i)
          (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i)
        let _ : Nontrivial (A i) := ρ.toRingHom.domain_nontrivial
        have hF : fac ≫ (Ub i).ι = j₀ :=
          actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
        have hJ : j₀ ≫ q = Spec.map (CommRingCat.ofHom coeff) := by
          dsimp only [j₀,q,originalSurfaceAffineParameterMap,coeff]
          exact pullback.lift_snd _ _ _
        have hf : coeff.Flat := actual_flat_polynomial_field_coeff_map k (A i)
        have hP := actual_native_rees_proj_flat_over_bezout coeff J hf
        have hEq : (Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ fac) ≫
            (Ub i).ι ≫ q =
            Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ Spec.map (CommRingCat.ofHom coeff) := by
          calc
            _ = Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫
                ((fac ≫ (Ub i).ι) ≫ q) := by simp only [Category.assoc]
            _ = Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ (j₀ ≫ q) :=
              congrArg (fun u => Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ u ≫ q) hF
            _ = _ := congrArg (Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ ·) hJ
        exact hEq.symm ▸ hP
      · change Flat (𝟙 O.val.toScheme ≫ O.val.ι ≫ q)
        rw [Category.id_comp]
        infer_instance
    have hEq : j ≫ (f ≫ q) = pA ≫ a.baseOpen.ι ≫ q :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hArrow).trans (Category.assoc _ _ _))
    exact hEq.symm ▸ hApp
  exact H

end
end BiranII.OriginalFirstRelativeFamilyFlat
