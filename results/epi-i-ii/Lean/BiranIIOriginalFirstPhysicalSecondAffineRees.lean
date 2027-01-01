import BiranIIOriginalFirstPhysicalSigmaGoodOpenCenter
import Mathlib.RingTheory.ReesAlgebra
import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The actual second Rees construction on an affine open of the restricted
original relative first family. The projected parameter is the original
one; the original marked sections specify the center, not lifts to the
second blowup. -/
namespace BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


local notation "zPar" => (parameterZero (k := k))

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Z" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))
local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

def originalFirstPhysicalSecondAffineIdeal (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalSecondReesBase R).Opens)
    (V : (Z t D).affineOpens) : Ideal Γ(Z t D, V.val) :=
  (Jcenter t r M D).ideal V

local notation "J2" => (originalFirstPhysicalSecondAffineIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "P2" t:arg r:arg M:arg D:arg V:arg => (Proj (reesAlgebra.grade (J2 t r M D V)))

theorem actual_original_first_physical_second_affine_ideal_readback
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens) :
    J2 t r M D V = ⨅ a, RingHom.ker (((q t r M D a).app V.val).hom) := by
  let B : Scheme.{u} := Z t D
  let K : (Σ i, Marks i) → B.IdealSheafData := fun a => (q t r M D a).ker
  have he (a : Σ i, Marks i) :
      (K a).ideal V = RingHom.ker (((q t r M D a).app V.val).hom) := by
    let _ : IsClosedImmersion (q t r M D a) :=
      actual_original_first_physical_sigma_open_mark_closed (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 D a
    exact Scheme.Hom.ker_apply (q t r M D a) V
  change (iInf K).ideal V = _
  rw [Scheme.IdealSheafData.ideal_iInf K, iInf_apply]
  exact congrArg (fun Q : (Σ i, Marks i) → Ideal Γ(B, V.val) => iInf Q) (funext he)

def originalFirstPhysicalSecondAffineProjection (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → Entry i t r) (D : (physicalSecondReesBase R).Opens)
    (V : (Z t D).affineOpens) : P2 t r M D V ⟶ Z t D :=
  Proj.toSpecCoeff (R := Γ(Z t D, V.val)) (reesAlgebra.grade (J2 t r M D V)) ≫
    V.property.fromSpec

local notation "b2" => (originalFirstPhysicalSecondAffineProjection (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_physical_second_affine_same_parameter
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens) :
    b2 t r M D V ≫ (pullback.snd (f t) D.ι ≫ D.ι ≫ mu t) =
      b2 t r M D V ≫
        (pullback.fst (f t) D.ι ≫ pullback.fst Pu (mu t) ≫ Pu) := by
  let T : Scheme.{u} := pullback Pu (mu t)
  let U : Scheme.{u} := D.toScheme
  let B : Scheme.{u} := Z t D
  let p₁ : B ⟶ T := pullback.fst (f t) D.ι
  let p₂ : B ⟶ U := pullback.snd (f t) D.ι
  have h₁ : p₁ ≫ f t = p₂ ≫ D.ι := pullback.condition
  have h₂ : pullback.fst Pu (mu t) ≫ Pu = f t ≫ mu t := pullback.condition
  have h : p₂ ≫ D.ι ≫ mu t = p₁ ≫ pullback.fst Pu (mu t) ≫ Pu :=
    (Category.assoc p₂ D.ι (mu t)).symm.trans
      ((congrArg (· ≫ mu t) h₁.symm).trans
        ((Category.assoc p₁ (f t) (mu t)).trans (congrArg (p₁ ≫ ·) h₂.symm)))
  exact congrArg (b2 t r M D V ≫ ·) h

theorem actual_original_first_physical_second_mark_same_parameter
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) (a : Σ i, Marks i) :
    q t r M D a ≫ (pullback.snd (f t) D.ι ≫ D.ι ≫ mu t) = D.ι ≫ mu t := by
  rw [← Category.assoc,
    (actual_original_first_physical_sigma_open_mark_projections (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M D a).2,
    Category.id_comp]

end
end BiranII.OriginalFirstPhysicalSecondAffineRees
