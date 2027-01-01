import BiranIIOriginalFirstRelativeFamilyFlat
import EPIActualOriginalFirstMarkedProjSmooth

/-! The exact original first glued threefold is smooth over k.
Same actual open cover, same projection Pu, and native marked Proj
ground arrows as in the existing flat-family theorem. No assertion that
Pu itself is smooth at the central crossing. -/
namespace EPI.ActualOriginalFirstTotalSmooth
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

open EPI.ActualOriginalFirstMarkedProjSmooth
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i))
theorem actual_original_first_total_smooth_over_ground
    (hY : SmoothOfRelativeDimension 2 π)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (hEta : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    SmoothOfRelativeDimension 3 (Pu ≫ originalParameterProjection k) := by
  let f := originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let q₀ : Xb ⟶ Spec (CommRingCat.of (Polynomial k)) :=
    pullback.snd π (originalParameterProjection k)
  let q : Xb ⟶ Spec (CommRingCat.of k) := q₀ ≫ originalParameterProjection k
  let _ : SmoothOfRelativeDimension 2 π := hY
  let _ : SmoothOfRelativeDimension 1 (originalParameterProjection k) := by
    change SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    simp_rw [ConcreteCategory.hom_ofHom, ← Polynomial.algebraMap_eq,
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv k (Fin 1))
  let _ : SmoothOfRelativeDimension 2 q₀ :=
    inferInstanceAs (SmoothOfRelativeDimension 2 (pullback.snd π (originalParameterProjection k)))
  have hq : SmoothOfRelativeDimension 3 q :=
    inferInstanceAs (SmoothOfRelativeDimension (2 + 1) (q₀ ≫ originalParameterProjection k))
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := originalFirstRelativeGluingData
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
    (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 3)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 3) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 3)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)) hRing
  let _ : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 3) := hLocal
  have H : SmoothOfRelativeDimension 3 (f ≫ q) := by
    apply @IsZariskiLocalAtSource.of_openCover (@SmoothOfRelativeDimension.{u} 3)
      hLocal _ _ _ d.cover
    intro a
    let j := originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a
    let pA := originalFirstReesComponent (π := π) (A := A) (v := v) (hv := hv) (I := I) a
    have hCart := actual_original_first_glued_chart_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p)
      (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a
    have hArrow : j ≫ f = pA ≫ a.baseOpen.ι := hCart.w.symm
    have hApp : SmoothOfRelativeDimension 3 (pA ≫ a.baseOpen.ι ≫ q) := by
      rcases a with ⟨i | O⟩
      · let J : Ideal (Polynomial (A i)) :=
          originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)
        let fac := originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
        let j₀ := originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i)
        let coeff := Polynomial.mapRingHom (algebraMap k (A i))
        let g : k →+* Polynomial (A i) :=
          (Polynomial.C : A i →+* Polynomial (A i)).comp (algebraMap k (A i))
        have hF : fac ≫ (Ub i).ι = j₀ :=
          actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
        have hJ₀ : j₀ ≫ q₀ = Spec.map (CommRingCat.ofHom coeff) := by
          dsimp only [j₀,q₀,originalSurfaceAffineParameterMap,coeff]
          exact pullback.lift_snd _ _ _
        have hCoeff : coeff.comp (Polynomial.C : k →+* Polynomial k) = g := by
          apply RingHom.ext
          intro r
          change Polynomial.map (algebraMap k (A i)) (Polynomial.C r) =
            Polynomial.C (algebraMap k (A i) r)
          rw [Polynomial.map_C]
        have hJ : j₀ ≫ q = Spec.map (CommRingCat.ofHom g) := by
          change j₀ ≫ (q₀ ≫ originalParameterProjection k) = _
          rw [← Category.assoc, hJ₀]
          change Spec.map (CommRingCat.ofHom coeff) ≫
            Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) = _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hCoeff]
        have hP := actual_original_first_marked_proj_smooth_over_ground
          (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i)
          (I := I) (hI := hI) (avoid := avoid i) (hp := owns i) (coord i) (hKer i) (hEta i)
        have hEq : (Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ fac) ≫
            (Ub i).ι ≫ q =
            Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ Spec.map (CommRingCat.ofHom g) := by
          calc
            _ = Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫
                ((fac ≫ (Ub i).ι) ≫ q) := by simp only [Category.assoc]
            _ = Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ (j₀ ≫ q) :=
              congrArg (fun u => Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ u ≫ q) hF
            _ = _ := congrArg (Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ ·) hJ
        exact hEq.symm ▸ hP
      · change SmoothOfRelativeDimension 3 (𝟙 O.val.toScheme ≫ O.val.ι ≫ q)
        rw [Category.id_comp]
        exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 3) hq O.val.ι
    have hEq : j ≫ (f ≫ q) = pA ≫ a.baseOpen.ι ≫ q :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hArrow).trans (Category.assoc _ _ _))
    exact hEq.symm ▸ hApp
  change SmoothOfRelativeDimension 3 ((f ≫ q₀) ≫ originalParameterProjection k)
  rw [Category.assoc]
  exact H

end
end EPI.ActualOriginalFirstTotalSmooth
