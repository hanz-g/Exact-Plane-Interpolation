import BiranIIOriginalFirstPrebaseMarkedThreeOpenCover
import BiranIIOriginalFirstPrebaseActualTauChartBundle
import BiranIIOriginalFirstPrebaseActualAxisChartBundle
import EPIActualNativeReesCoordinateChartSmooth
import EPIActualNativeReesCoordinateChartSmoothMixed

/-! Smoothness of the literal native first marked Proj, over the original
ground field (not over the degeneration parameter at the crossing).
The strict three-chart cover and its true arrows are unchanged, and
the ground map is the actual original polynomial coefficient. -/
namespace EPI.ActualOriginalFirstMarkedProjSmooth
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstPrebaseCoordinateCoeff
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hp : Set.range (p i) ⊆ Set.range v)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "ρ" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseCoordinateCenter reesAlgebra

open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.OriginalFirstPrebaseMarkedThreeOpenCover
open BiranII.OriginalFirstPrebaseActualTauChartBundle BiranII.OriginalFirstPrebaseActualAxisChartBundle
open EPI.ActualNativeReesCoordinateChartSmooth
open EPI.ActualNativeReesCoordinateChartSmoothMixed
open BiranII.OriginalFirstFixedTensorCoordinateBundle

include hI avoid in
theorem actual_original_first_marked_proj_smooth_over_ground
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEta : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    SmoothOfRelativeDimension 3
      (Proj.toSpecCoeff (R := Polynomial A) (grade J) ≫
        Spec.map (CommRingCat.ofHom
          ((Polynomial.C : A →+* Polynomial A).comp (algebraMap k A)))) := by
  let P := MvPolynomial (Option (Fin 2)) k
  let F : P →+* Polynomial A := originalFirstPrebaseCoordinateCoeff coord
  let s : Option (Fin 2) → Polynomial A := fun j => F (MvPolynomial.X j)
  let hSpan : Ideal.span (Set.range s) = J := actual_original_first_prebase_three_generators
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
    (hI := hI) (avoid := avoid) (hp := hp) coord hKer
  let hs (j : Option (Fin 2)) : s j ∈ J := hSpan ▸ Ideal.subset_span ⟨j,rfl⟩
  let g : k →+* Polynomial A := (Polynomial.C : A →+* Polynomial A).comp (algebraMap k A)
  have hF : F.comp (MvPolynomial.C : k →+* P) = g := by
    apply RingHom.ext
    intro r
    change Polynomial.map (AlgHom.toRingHom coord)
      (MvPolynomial.optionEquivLeft k (Fin 2) (MvPolynomial.C r)) =
      Polynomial.C (algebraMap k A r)
    rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
    exact congrArg Polynomial.C (coord.commutes r)
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 3)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 3) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 3)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)) hRing
  let cov := originalFirstPrebaseMarkedThreeOpenCover
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
    (hI := hI) (avoid := avoid) (hp := hp) coord hKer
  change SmoothOfRelativeDimension 3
    (Proj.toSpecCoeff (R := Polynomial A) (grade J) ≫ Spec.map (CommRingCat.ofHom g))
  apply @IsZariskiLocalAtSource.of_openCover (@SmoothOfRelativeDimension.{u} 3)
    hLocal _ _ _ cov
  intro j
  let a : Option (Fin 2) := j
  change SmoothOfRelativeDimension 3
    (Proj.awayι (grade J) (monomialDegreeOne (hs a))
      (monomialDegreeOne_mem_grade (hs a)) (by decide : 0 < (1 : ℕ)) ≫
      (Proj.toSpecCoeff (R := Polynomial A) (grade J) ≫
        Spec.map (CommRingCat.ofHom g)))
  rw [← Category.assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← hF]
  have hBundle (b : Option (Fin 2)) :
      FixedTensorCoordinateChart F
        (algebraMap (Polynomial A)
          (HomogeneousLocalization.Away (grade J) (monomialDegreeOne (hs b))))
        (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set (Option (Fin 2))) b).toRingHom := by
    cases b with
    | none =>
      exact originalFirstPrebaseActualTauChartBundle
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
        (hI := hI) (avoid := avoid) (hp := hp) coord hKer hEta
    | some b =>
      exact originalFirstPrebaseActualAxisChartBundle
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
        (hI := hI) (avoid := avoid) (hp := hp) coord hKer hEta b
  have hNative (b : Option (Fin 2)) :
      SmoothOfRelativeDimension (Nat.card (Option (Fin 2)))
        (Spec.map (CommRingCat.ofHom
          ((algebraMap (Polynomial A)
            (HomogeneousLocalization.Away (grade J) (monomialDegreeOne (hs b)))).comp
            (F.comp (MvPolynomial.C : k →+* P))))) :=
    actual_native_rees_coordinate_chart_smooth_over_ground_mixed
      (σ := Option (Fin 2)) (k := k) (S := Polynomial A) F J hs b (hBundle b)
  let fChart := Spec.map (CommRingCat.ofHom
    ((algebraMap (Polynomial A)
      (HomogeneousLocalization.Away (grade J) (monomialDegreeOne (hs a)))).comp
      (F.comp (MvPolynomial.C : k →+* P))))
  change SmoothOfRelativeDimension 3 fChart
  have hN : SmoothOfRelativeDimension (Nat.card (Option (Fin 2))) fChart := hNative a
  have hn : Nat.card (Option (Fin 2)) = 3 := by simp
  exact Eq.mp (congrArg (fun n : ℕ => SmoothOfRelativeDimension n fChart) hn) hN

end
end EPI.ActualOriginalFirstMarkedProjSmooth
