import BiranIIOriginalPhysicalSelectedFamilyWithPrescribedTopLayer

namespace BiranII.OriginalPhysicalSelectedFamilyWithPrescribedDefect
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

universe w'
variable {Marks : ι → Type w'}

open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalPhysicalSelectedFamilyWithPrescribedTopLayer
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalFirstPlaneCoordinateWitness BiranII.OriginalTauFirstPlaneLabels
open EPIPaperI.CriticalProjectiveX0WeightFrame

/-- Forget the top layer on the very same family, including the chosen
component maps, marks, and plane identifications. -/
theorem actual_original_physical_selected_family_with_prescribed_defect
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hY : IsProper π)
    (coord : ∀ i, AxisPolynomial k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    [hCoord : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))]
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (sV : Finset ι) (weightV : ι → ℕ) :
    SelectedFamily (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) (fun defect _ => defect) coord hKer dir s weight D₀ sV weightV := by
  classical
  obtain ⟨R,β,r,b,hTail⟩ :=
    actual_original_physical_selected_family_with_prescribed_top_layer
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hY coord hKer dir hDir
      s weight D₀ hD₀ sV weightV
  let _ : Algebra k R := (β.hom.comp Polynomial.C).toAlgebra
  let t : R := β.hom Polynomial.X
  obtain ⟨h0,M,hProper,hEt,hRead,hEtCommon,hRegT,hβr,hr,hM,hAxes,e,he,hGoodD,δ,hED,hδ,hAff,hRest⟩ := hTail
  obtain ⟨V',hOwn,hForeign,hCover,hOverlap,hEach,hEtBase,hPointE,hGood,α,hα,hPoint,hOpen,hFlat,hAll⟩ :=
    hRest
  refine ⟨R,β,r,b,h0,M,hProper,hEt,hRead,hEtCommon,hRegT,hβr,hr,hM,hAxes,e,he,hGoodD,
    δ,hED,hδ,hAff,V',hOwn,hForeign,hCover,hOverlap,hEach,hEtBase,hPointE,hGood,α,hα,hPoint,hOpen,hFlat,?_⟩
  intro i Vbase eV JG bV Jcent
  obtain ⟨vE,hvE,hInt⟩ := hAll i
  refine ⟨vE,hvE,?_⟩
  intro fE Esel Bsel eSel Dsel
  refine ⟨hInt.1,hInt.2.1,hInt.2.2.1,?_⟩
  intro hi
  obtain ⟨bSel,lE,eP,mZero,mOwn,mSel,hPull,hCoordP,hGround,hCompat,hIso,hBase,
    hZero,hOwn',hSel,hK,hDisj,hMarked,hJet,_⟩ := hInt.2.2.2 hi
  exact ⟨bSel,lE,eP,mZero,mOwn,mSel,hPull,hCoordP,hGround,hCompat,hIso,hBase,
    hZero,hOwn',hSel,hK,hDisj,hMarked,hJet⟩

end
end BiranII.OriginalPhysicalSelectedFamilyWithPrescribedDefect
