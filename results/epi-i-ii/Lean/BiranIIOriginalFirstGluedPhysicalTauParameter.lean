import BiranIIOriginalFirstGluedPhysicalTauChart
import BiranIIOriginalFirstGluedMarkedChartParameter
import BiranIIOriginalNativePrunedReesRestriction

namespace BiranII.OriginalFirstGluedPhysicalTauParameter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

open BiranII.OriginalFirstGluedPhysicalTauChart BiranII.OriginalFirstGluedMarkedChartParameter
open BiranII.OriginalNativePrunedReesRestriction
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalFirstGluedRelativeGraphSection

local notation "chart" => (originalFirstGluedPhysicalTauChart (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_glued_physical_tau_parameter
    (i : ι) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    chart i hτ ≫ Pu =
      Spec.map (@CommRingCat.ofHom (Polynomial (A i)) (Hi i hτ) _ _
        (originalNativeTauAwayCoeff (Jb i) hτ)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))) := by
  let W := CommRingCat.of (Hi i hτ)
  let P := CommRingCat.of (Polynomial (A i))
  let Q := CommRingCat.of (Polynomial k)
  let b : P ⟶ W := @CommRingCat.ofHom (Polynomial (A i)) (Hi i hτ) _ _
        (originalNativeTauAwayCoeff (Jb i) hτ)
  let c : Q ⟶ P := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))
  let iτ : Spec W ⟶ Proj (Gri i) := tauι i hτ
  let sc : Proj (Gri i) ⟶ Spec P := Proj.toSpecCoeff (R := Polynomial (A i)) (Gri i)
  let e : Proj (Gri i) ⟶ Zb := leg i
  have h₁ : e ≫ Pu = sc ≫ Spec.map c :=
    actual_original_first_glued_marked_chart_parameter (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i
  have h₂ : iτ ≫ sc = Spec.map b :=
    Proj.awayι_toSpecCoeff (R := Polynomial (A i)) (Gri i)
      (reesAlgebra.monomialDegreeOne_mem_grade hτ) (by decide : 0 < (1 : ℕ))
  change (iτ ≫ e) ≫ Pu = Spec.map b ≫ Spec.map c
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f : Proj (Gri i) ⟶ Spec Q => iτ ≫ f) h₁).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun f : Spec W ⟶ Spec P => f ≫ Spec.map c) h₂)))

end
end BiranII.OriginalFirstGluedPhysicalTauParameter
