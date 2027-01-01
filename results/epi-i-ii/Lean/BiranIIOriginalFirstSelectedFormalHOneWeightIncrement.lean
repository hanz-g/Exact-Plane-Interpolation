import BiranIINativeFormalExceptionalFiniteHOneIncrement
import BiranIINativeOldWeightedLineShift
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

/-! The actual original first formal weighted Q increments at the
same original exceptional label. Every weight increment preserves
finiteness of H¹ over k[[τ]], by the actual residue trace and native
flat-pulled ideal multiplication. No projective finiteness assumed. -/
namespace BiranII.OriginalFirstSelectedFormalHOneWeightIncrement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFirstSelectedFormalExceptionalTrace BiranII.NativeFormalExceptionalFiniteHOneIncrement
open BiranII.NativeOldWeightedLineShift
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalLabelKernel
open BiranII.OriginalFirstPrebaseExceptionalWeightedTrace BiranII.NativeRationalPointFrameChoice
open BiranII.OriginalFirstSelectedFormalTotalWeightedSquare BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSelectedFormalBranchFlat BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.RegularPrincipalIdealOpenCover
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry BigOperators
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
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
local notation "tau" => (Spec.map (CommRingCat.ofHom qe))
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


local notation "z₀" => (parameterZero (k := k))
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ pullback.fst Pu z₀)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
attribute [local instance] MvPolynomial.gradedAlgebra

def FormalHOneWeightStep (k : Type u) [Field k] {T : Scheme.{u}}
    (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k))) (Q Q' : T.Modules) : Prop :=
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  Module.Finite (PowerSeries k) (Cohomology Q 1) →
    Module.Finite (PowerSeries k) (Cohomology Q' 1)

theorem actual_original_first_selected_formal_HOne_weight_increment
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = tau)
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (i : ι) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEt : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let rT := pullback.snd pE l
    let pZ : T ⟶ Zb := (pullback.fst pE l ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Y := pZ ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let JV : (Zb).IdealSheafData := ∏ a ∈ sV, (((oldMark a).ker).comap proj) ^ nV a
    let _ : DecidableEq ι := Classical.decEq ι
    let nV' (a : ι) := nV a + if a = i then 1 else 0
    let JV' : (Zb).IdealSheafData := ∏ a ∈ sV, (((oldMark a).ker).comap proj) ^ nV' a
    let Q := siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV.sheaf)
    let Q' := siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV'.sheaf)
    FormalHOneWeightStep k rT Q Q' := by
  classical
  intro X₀ pX X' pE T rT pZ toY JV _decI nV' JV' Q Q'
  obtain ⟨_ρ,_uT,_hρY,_hρS,_Hρ,_huY,_huS,_Hleft,_H,hpFlat,_hρFlat,_hρAff,_hDR,_hJ,_eQ⟩ :=
    actual_original_first_selected_formal_total_weighted_square
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl sV nV D₀ hD₀
  let _ : Flat pZ := hpFlat
  let W : (Zb).IdealSheafData := (oldMark i).ker.comap proj
  let K := W.comap pZ
  let D := (Scheme.Modules.pullback toY).obj D₀
  have hD := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hJV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hW : RegularPrincipalAroundEveryPoint W := by
    simpa only [Finset.prod_singleton,pow_one,W] using
      (actual_original_first_weighted_vertical_global_atlas
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) ({i} : Finset ι) (fun _ => 1))
  have hQ : HasNativeCofinalFrames Q :=
    actual_site_tensor_has_native_cofinal_frames D ((Scheme.Modules.pullback pZ).obj JV.sheaf)
      hD (pullback_hasNativeCofinalFrames pZ JV.sheaf (ideal_hasNativeCofinalFrames JV hJV))
  let J : ι → (Zb).IdealSheafData := fun a => (oldMark a).ker.comap proj
  have hProd : (∏ a ∈ sV, J a ^ (if a = i then 1 else 0)) = W := by
    rw [Finset.prod_eq_single i]
    · simp only [ite_true,pow_one,J,W]
    · intro a _ha hne
      simp only [ite_eq_right hne,pow_zero]
    · intro h
      exact (h hi).elim
  have hL : JV' = JV * W := by
    change (∏ a ∈ sV, J a ^ (nV a + if a = i then 1 else 0)) =
      (∏ a ∈ sV, J a ^ nV a) * W
    rw [← hProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _ha
    exact pow_add (J a) (nV a) (if a = i then 1 else 0)
  let eW : (Scheme.Modules.pullback pZ).obj W.sheaf ≅ K.sheaf :=
    asIso (W.pullbackSheafHom pZ)
  obtain ⟨eShift⟩ := actual_native_old_weighted_line_shift pZ D hD JV W JV' hJV hW hL eW
  have hTrace : Comparison k pZ rT (emb i) (pullback.snd uY (p i)) K Q (nV i) :=
    actual_original_first_selected_formal_exceptional_trace
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl sV nV D₀ hD₀ i hi coord hKer hEt
  intro hOld
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  let _ : Module.Finite (PowerSeries k) (Cohomology (siteTensor Q K.sheaf) 1) :=
    actual_native_formal_exceptional_trace_HOne_finite_increment
      k pZ rT (emb i) (pullback.snd uY (p i)) K Q (nV i) hTrace hQ hOld
  exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso (PowerSeries k) eShift 1)

end
end BiranII.OriginalFirstSelectedFormalHOneWeightIncrement
