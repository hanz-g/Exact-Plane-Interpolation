import BiranIIOriginalFirstFlatPulledChartRoster
import BiranIINativeFlatAffineAcyclicOffPacket
import BiranIINativeFlatAffineAcyclicMarkedPacket

/-! Each affine refinement subordinate to the actual original
off/marked pulled chart cover has an actual Cartesian scheme above
it, with its actual coefficient map an iso and all positive structure
cohomology vanishing. These are the same q,j needed by both the
ordinary direct-image and the genuine framed-line H¹ basis. -/
namespace BiranII.OriginalFirstFlatMarkedAffineAcyclicCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.OriginalFirstMarkedRangeCartesian BiranII.NativeFlatPulledReesCharts BiranII.NativeFlatPulledAffineChart
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstCenterRangeReesProj reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstFlatPulledChartRoster BiranII.NativeReesAffineRefinement
open BiranII.OriginalFirstMarkedFlatReesHZero BiranII.OriginalFirstMarkedFlatReesAcyclic
open BiranII.NativeNoetherianAffineTildeAcyclic BiranII.NativeFlatAffineAcyclicChartPacket
open BiranII.NativeFlatChainedReesRangeClaims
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_flat_marked_affine_acyclic_charts
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
    (hKer : ∀ i, RingHom.ker (BiranII.OriginalSurfaceAffineLabel.originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    {S : Scheme.{u}} [IsLocallyNoetherian S] (ρ : S ⟶ Xb) [Flat ρ] [IsAffineHom ρ] :
    let U (i : ι) := originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)
    let Q (i : ι) := nativeFlatPulledAffineChart ρ (U i)
    let W' := ρ ⁻¹ᵁ Wb
    let _T := pullback proj ρ
    let u := pullback.snd proj ρ
    let C : Option ι → S.Opens := fun a => a.elim W' (fun i => (Q i).V.val)
    CoverPacket u C := by
  classical
  intro U Q W' _T u C
  let j (i : ι) := (Q i).V.property.fromSpec
  let _ : ∀ i, IsOpenImmersion (j i) := fun i =>
    IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen (Q i).V.val from (Q i).V.property)
  obtain ⟨off,m,hOff,hM,hCov⟩ :=
    actual_original_first_flat_pulled_chart_roster
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) ρ
  have hRange (i : ι) : (j i).opensRange = (Q i).V.val :=
    TopologicalSpace.Opens.ext
      ((Scheme.Hom.coe_opensRange (j i)).trans (Q i).V.property.range_fromSpec)
  have hCover : (⨆ a, C a) = ⊤ := by
    change W' ⊔ (⨆ i, (j i).opensRange) = ⊤ at hCov
    rw [show (fun i => (j i).opensRange) = (fun i => (Q i).V.val) from funext hRange] at hCov
    exact (iSup_option_elim W' (fun i => (Q i).V.val)).trans hCov
  refine ⟨hCover,?_⟩
  intro a V hV
  cases a with
  | none =>
    change V.val ≤ W' at hV
    exact actual_off_affine_acyclic_packet u W' off hOff V hV
  | some i =>
    change V.val ≤ (Q i).V.val at hV
    let B := Γ(Xb,(U i).val)
    let K : Ideal B := I.ideal (U i)
    let c : B →+* Γ(S,(Q i).V.val) := (Q i).coeff.hom
    have hc : c.Flat := (Q i).coeffFlat
    have h0 (s : B →+* Γ(S,V.val)) (hs : s.Flat) :
        NativeMarkedRangeReesHZeroClaim Γ(S,V.val) (K.map s) :=
      actual_original_first_marked_range_flat_rees_structure_sections
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) (coord := coord i)
        (hEt := hEt i) (hKer := hKer i) Γ(S,V.val) s hs
    have hZ (s : B →+* Γ(S,V.val)) (hs : s.Flat) :
        NativeMarkedRangeReesHigherZeroClaim Γ(S,V.val) (K.map s) :=
      actual_original_first_marked_range_flat_rees_higher_zero
        (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) (coord := coord i)
        (hEt := hEt i) (hKer := hKer i) Γ(S,V.val) s hs
    let J : Ideal Γ(S,(Q i).V.val) := K.map c
    have hClaims (r : Γ(S,(Q i).V.val) →+* Γ(S,V.val)) (hr : r.Flat) :
        NativeMarkedRangeReesHZeroClaim Γ(S,V.val) (J.map r) ∧
          NativeMarkedRangeReesHigherZeroClaim Γ(S,V.val) (J.map r) :=
      actual_native_flat_chained_rees_range_claims K c hc r hr h0 hZ
    exact actual_marked_affine_acyclic_packet u (Q i).V V hV J (m i) (hM i) hClaims

end
end BiranII.OriginalFirstFlatMarkedAffineAcyclicCharts
