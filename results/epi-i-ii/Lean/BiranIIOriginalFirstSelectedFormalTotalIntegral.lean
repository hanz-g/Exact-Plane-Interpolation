import BiranIIOriginalFirstSelectedFormalGenericFibre
import BiranIIOriginalFirstRelativeFamilyFlat
import BiranIINativeDVRFlatTotalIntegral
import BiranIINativeFormalGenericOpenCoefficients

/-! The actual FIRST formal total, before blowing up moving sections,
on the same original chosen complete-DVR branch l. Its generic open
is the literal original first fraction fibre, and flatness comes
from the actual glued first Rees. -/
namespace BiranII.OriginalFirstSelectedFormalTotalIntegral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstSelectedFormalGenericFibre
open BiranII.OriginalFirstRelativeFamilyFlat
open BiranII.NativeDVRFlatTotalIntegral BiranII.NativeFormalGenericOpenCoefficients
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
variable {R : Type u} [CommRing R] [Algebra k R]
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)))))
local notation "q" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

theorem actual_original_first_selected_formal_total_integral
    [IsIntegral Y] (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom q)) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let pT := pullback.snd pE l
    let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨pT⟩
    Flat pT ∧ IsIntegral T ∧
      IsIntegral (T.basicOpen (baseRingToGlobalSections (PowerSeries k) T (PowerSeries.X : PowerSeries k))).toScheme := by
  intro X₀ pX X' pE T pT overT
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := overT
  let _ : Flat Pu :=
    actual_original_first_relative_family_flat
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  let _ : Flat pX := inferInstanceAs (Flat (pullback.snd Pu (mu t)))
  let _ : Flat pE := inferInstanceAs (Flat (pullback.snd pX E.ι))
  let _ : Flat pT := inferInstanceAs (Flat (pullback.snd pE l))
  let _ : Flat (T ↘ Spec (CommRingCat.of (PowerSeries k))) := by
    change Flat pT
    exact inferInstanceAs (Flat (pullback.snd pE l))
  let g := iL ≫ l
  let _ : IsIntegral (pullback pE g) :=
    actual_original_first_selected_formal_generic_fibre_integral
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
      (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  let τ := baseRingToGlobalSections (PowerSeries k) T (PowerSeries.X : PowerSeries k)
  let O := T.basicOpen τ
  obtain ⟨qL,Hq,_⟩ := actual_native_formal_generic_open_coefficients (X := T) k
  have H : IsPullback (O.ι ≫ pullback.fst pE l) qL pE g :=
    Hq.flip.paste_horiz (IsPullback.of_hasPullback pE l)
  have hI' : IsIntegral O.toScheme := IsIntegral.of_isIso H.isoPullback.inv
  have hTot : IsIntegral T := actual_native_DVR_flat_total_integral_of_generic k hI'
  exact ⟨inferInstance,hTot,hI'⟩

end
end BiranII.OriginalFirstSelectedFormalTotalIntegral
