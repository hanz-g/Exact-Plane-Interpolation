import BiranIIOriginalFirstSelectedFormalTotalWeightedSquare
import BiranIIOriginalFirstSelectedFormalTotalIntegral
import BiranIIOriginalFirstFlatMarkedAffineAcyclicCharts
import BiranIINativeAffineAcyclicChartPullbackAllDegree

/-! Compare all cohomological degrees over the ground field on the first formal total space via the Cartesian square and acyclic direct image. This preserves the choice of l and the marking over D_R. -/
namespace BiranII.OriginalFirstSelectedFormalUnweightedAllDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalSelectedFormalBranchFlat
open BiranII.OriginalFirstSelectedFormalTotalWeightedSquare BiranII.OriginalFirstSelectedFormalTotalIntegral
open BiranII.OriginalFirstFlatMarkedAffineAcyclicCharts BiranII.NativeAffineAcyclicChartPullbackAllDegree
open BiranII.OriginalFirstCenterAffineRange BiranII.NativeFlatPulledAffineChart
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.NativeFlatAffineAcyclicChartPacket
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

def FormalFirstUnweightedAllDegreeComparison (k : Type u) [Field k] {T S : Scheme.{u}}
    (rT : T ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (rS : S ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (D : T.Modules) (DR : S.Modules) (n : ℕ) : Prop :=
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  let _ : S.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rS⟩
  Nonempty (Cohomology D n ≃ₗ[PowerSeries k] Cohomology DR n)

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
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k))))
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


theorem actual_original_first_selected_formal_unweighted_all_degree
    [IsIntegral Y] [LocallyOfFiniteType π]
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = tau)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) (n : ℕ) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let T := pullback pE l
    let rT := pullback.snd pE l
    let pZ : T ⟶ Zb := (pullback.fst pE l ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Y := pZ ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    let _YR := pullback π gk
    let DR := (Scheme.Modules.pullback (pullback.fst π gk)).obj D₀
    let D := (Scheme.Modules.pullback toY).obj D₀
    FormalFirstUnweightedAllDegreeComparison k rT (pullback.snd π gk) D DR n := by
  classical
  intro X₀ pX X' pE T rT pZ toY YR DR D
  obtain ⟨ρ,uT,_hρY,_hρS,_Hρ,huY,huS,Hleft,_HT,_hpZ,hρFlat,hρAff,hDR,_hJ,_eQ⟩ :=
    actual_original_first_selected_formal_total_weighted_square
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl (∅ : Finset ι) (fun _ => 0) D₀ hD₀
  let _ : Flat ρ := hρFlat
  let _ : IsAffineHom ρ := hρAff
  let _ : IsLocallyNoetherian YR :=
    inferInstanceAs (IsLocallyNoetherian (pullback π gk))
  let _ : IsIntegral T :=
    (actual_original_first_selected_formal_total_integral
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl).2.1
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rT⟩
  let _ : YR.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨pullback.snd π gk⟩
  let _ : uT.IsOver (Spec (CommRingCat.of (PowerSeries k))) := ⟨huS⟩
  let Tcan : Scheme.{u} := pullback proj ρ
  let ucan : Tcan ⟶ YR := pullback.snd proj ρ
  let e : T ≅ Tcan := Hleft.isoPullback
  have he : e.inv ≫ uT = ucan := Hleft.isoPullback_inv_snd
  let U (i : ι) := originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)
  let Q (i : ι) := nativeFlatPulledAffineChart ρ (U i)
  let W : YR.Opens := ρ ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I)
  let C : Option ι → YR.Opens := fun a => a.elim W (fun i => (Q i).V.val)
  have hC : CoverPacket ucan C :=
    actual_original_first_flat_marked_affine_acyclic_charts
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) coord hEt hKer ρ
  obtain ⟨hCov,hChart⟩ := hC
  have hChartT (i : Option ι) (V : YR.affineOpens) (hV : V.val ≤ C i) : Packet uT V := by
    obtain ⟨Z,q,j,H,hq,hZ⟩ := hChart i V hV
    let j' : Z ⟶ T := j ≫ e.inv
    have HT : IsPullback q j' V.property.fromSpec uT :=
      H.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
        (by
          change q ≫ 𝟙 _ = 𝟙 _ ≫ q
          exact (Category.comp_id q).trans (Category.id_comp q).symm)
        (by
          change j ≫ e.inv = 𝟙 _ ≫ j'
          exact (Category.id_comp j').symm)
        (by
          change V.property.fromSpec ≫ 𝟙 _ = 𝟙 _ ≫ V.property.fromSpec
          exact (Category.comp_id V.property.fromSpec).trans (Category.id_comp V.property.fromSpec).symm)
        (by
          change ucan ≫ 𝟙 _ = e.inv ≫ uT
          exact (Category.comp_id ucan).trans he.symm)
    exact ⟨Z,q,j',HT,hq,hZ⟩
  obtain ⟨eH⟩ :=
    actual_native_affine_acyclic_chart_pullback_all_degree (PowerSeries k) uT DR hDR C hCov hChartT n
  let eD : D ≅ (Scheme.Modules.pullback uT).obj DR :=
    (pullbackCongr huY.symm).app D₀ ≪≫ ((pullbackComp uT (pullback.fst π gk)).app D₀).symm
  exact ⟨(cohomologyBaseLinearEquivOfIso (PowerSeries k) eD n).trans eH⟩

end
end BiranII.OriginalFirstSelectedFormalUnweightedAllDegree
