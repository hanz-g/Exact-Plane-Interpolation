import BiranIIOriginalFirstGluedStandardReesChart
import BiranIIOriginalFirstAffineParameterZeroFibre

/-! The native same standard chart quotient by the literal coefficient
τ is an open of the actual original first absolute parameter-zero fibre,
with both actual projections. -/
namespace BiranII.OriginalFirstStandardReesZeroFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalFirstAffineParameterZeroFibre BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_standard_rees_zero_chart_open
    (i : ι) {x : Polynomial (A i)} (hx : x ∈ Jb i) :
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let a : Polynomial k →+* H := c.comp (Polynomial.mapRingHom (algebraMap k (A i)))
    let Jτ : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let q : H →+* H ⧸ Jτ := Ideal.Quotient.mk Jτ
    let g : k →+* H ⧸ Jτ := q.comp (a.comp Polynomial.C)
    let z := parameterZero (k := k)
    ∃ l : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ pullback Pu z,
      IsPullback (Spec.map (CommRingCat.ofHom q)) l (std i hx) (pullback.fst Pu z) ∧
      IsOpenImmersion l ∧ l ≫ pullback.snd Pu z = Spec.map (CommRingCat.ofHom g) := by
  intro H c a Jτ q g z
  let β : Spec (CommRingCat.of H) ⟶ Zb := std i hx
  have h₁ : IsOpenImmersion β :=
    actual_original_first_glued_standard_rees_open (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i hx
  have h₂ : β ≫ Pu = Spec.map (CommRingCat.ofHom a) :=
    actual_original_first_glued_standard_rees_over_parameter (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
      (avoid := avoid) (owns := owns) i hx
  have hxτ : a Polynomial.X = c Polynomial.X := by
    change c (Polynomial.map (algebraMap k (A i)) (Polynomial.X : Polynomial k)) = c Polynomial.X
    rw [Polynomial.map_X]
  let Result (D : Ideal H) : Prop :=
    let qD : H →+* H ⧸ D := Ideal.Quotient.mk D
    let gD : k →+* H ⧸ D := qD.comp (a.comp Polynomial.C)
    ∃ l : Spec (CommRingCat.of (H ⧸ D)) ⟶ pullback Pu z,
      IsPullback (Spec.map (CommRingCat.ofHom qD)) l β (pullback.fst Pu z) ∧
      IsOpenImmersion l ∧ l ≫ pullback.snd Pu z = Spec.map (CommRingCat.ofHom gD)
  have hD : Ideal.span ({a Polynomial.X} : Set H) = Jτ :=
    congrArg (fun y : H => Ideal.span ({y} : Set H)) hxτ
  have hRaw : Result (Ideal.span ({a Polynomial.X} : Set H)) :=
    actual_open_affine_parameter_zero_chart Pu β a h₂ h₁
  have hResult : Result Jτ := Eq.mp (congrArg Result hD) hRaw
  exact hResult

end
end BiranII.OriginalFirstStandardReesZeroFibre
