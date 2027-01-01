import BiranIIOriginalFirstPhysicalSecondSelectedAffineGraph
import BiranIIOriginalFirstPhysicalSecondActualAffineGraph

/-! Assemble the actual chosen branch graph and the actual affine descent.
The marks are the same original Σ entries; no abstract Hgraph is assumed. -/
namespace BiranII.OriginalFirstPhysicalSecondSelectedGraphGkInput
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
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

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondSelectedAffineGraph
open BiranII.OriginalFirstPhysicalSecondActualAffineGraph BiranII.OriginalPrincipalRatioGraph

private def graphCoeffArrow (C : CommRingCat.{u}) :
    C ⟶ CommRingCat.of (MvPolynomial (Fin 2) C) :=
  ConcreteCategory.ofHom (C := CommRingCat) (X := C)
    (Y := CommRingCat.of (MvPolynomial (Fin 2) C))
    (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C)

private def graphEvalArrow (C : CommRingCat.{u}) (axis : Fin 2 → C) :
    CommRingCat.of (MvPolynomial (Fin 2) C) ⟶ C :=
  ConcreteCategory.ofHom (C := CommRingCat)
    (X := CommRingCat.of (MvPolynomial (Fin 2) C)) (Y := C)
    (MvPolynomial.eval axis)

theorem actual_original_second_own_affine_graph_from_selected_branch
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ S := D.ι
    let X : Scheme.{u} := pullback pX inc
    let xD : X ⟶ X₀ := pullback.fst pX inc
    let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let cR : Spec P ⟶ S := Spec.map
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
    ∀ (V : X.affineOpens) (a : Σ i, Marks i),
      let mm : D.toScheme ⟶ X := q t r M D a
      let m₀ : S ⟶ X₀ := m t r M a
      let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
      let B : CommRingCat.{u} := Γ(X, V.val)
      let vv : Spec B ⟶ X := (show IsAffineOpen V.val from V.property).fromSpec
      let _α : Spec C ⟶ S := D.toScheme.isoSpec.inv ≫ inc
      ∀ (hwhole : (⊤ : D.toScheme.Opens) ≤ mm ⁻¹ᵁ V.val)
        (U : Scheme.{u}) (j : U ⟶ X₀) [_hOpen : IsOpenImmersion j]
        (sU : S ⟶ U) (etaU : U ⟶ Spec P) (dir : Fin 2 → k),
        let γR : S ⟶ Spec P :=
          Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun i => algebraMap k R (dir i))))
        ∀ (hV : V.val ≤ xD ⁻¹ᵁ j.opensRange)
          (_hSame : sU ≫ j = m₀)
          (_hSelected : IsPullback sU (𝟙 S) etaU γR)
          (_hBase : etaU ≫ cR = j ≫ pX),
          let hRange : Set.range (vv ≫ xD) ⊆ Set.range j := by
            rintro _ ⟨x, rfl⟩
            have ha : IsAffineOpen V.val := V.property
            have hvr : Set.range vv = (V.val : Set ↥X) := ha.range_fromSpec
            have hx : vv x ∈ V.val :=
              Eq.mp (congrArg (fun W : Set ↥X => vv x ∈ W) hvr) (show vv x ∈ Set.range vv from ⟨x, rfl⟩)
            have hpoint := hV hx
            change xD (vv x) ∈ Set.range j at hpoint
            simpa only [Scheme.Hom.comp_apply] using hpoint
          let l : Spec B ⟶ U := IsOpenImmersion.lift j (vv ≫ xD) hRange
          let eR : Spec B ⟶ Spec P := l ≫ etaU
          let zz : Spec C ⟶ Spec B := Spec.map (mm.appLE V.val ⊤ hwhole)
          let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π) (A := A) (v := v) (hv := hv)
            (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t D V
          let uD : R →+* C := (originalPrincipalRatioCoeff D).hom
          let P_D : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) C)
          let mD : Spec P_D ⟶ Spec P :=
            Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) uD))
          let evD : P_D ⟶ C := graphEvalArrow C (fun i => uD (algebraMap k R (dir i)))
          ∃ φ : MvPolynomial (Fin 2) C →+* B,
            IsPullback zz (Spec.map (𝟙 C)) (Spec.map (CommRingCat.ofHom φ)) (Spec.map evD) ∧
              φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom ∧
              Spec.map (CommRingCat.ofHom φ) ≫ mD = eR := by
  intro S X₀ pX inc X xD P cR V a mm m₀ C B vv α hwhole U j hOpen sU etaU dir
    γR hV hSame hSelected hBase hRange l eR zz cV uD P_D mD evD
  have hLarge : IsPullback zz α eR γR ∧ eR ≫ cR = Spec.map cV ≫ α :=
    actual_second_affine_selected_mark_graph_over_original (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M D V a hwhole U j sU etaU dir hV hSame hSelected hBase
  let cP : C ⟶ P_D := graphCoeffArrow C
  let cD : Spec P_D ⟶ Spec C := Spec.map cP
  have HC : IsPullback mD cD cR α :=
    actual_original_principal_ratio_coefficient_cartesian (k := k) t D
  let eD : Spec B ⟶ Spec P_D := HC.lift eR (Spec.map cV) hLarge.2
  let φ : MvPolynomial (Fin 2) C →+* B := (Spec.preimage eD).hom
  have hD := actual_second_own_affine_selected_graph_after_base_change (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    t r M D V a dir hwhole eR hLarge.1 hLarge.2
  exact ⟨φ, hD.1, hD.2⟩

end
end BiranII.OriginalFirstPhysicalSecondSelectedGraphGkInput
