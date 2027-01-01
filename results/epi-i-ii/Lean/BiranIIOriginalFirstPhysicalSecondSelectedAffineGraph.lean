import BiranIIOriginalFirstPhysicalSecondOwnMarkCartesianOverOriginal
import BiranIIOriginalFirstPhysicalSecondOwnMarkSplit

/-! The selected affine mark graph over the original marked base, preserving the
actual affine top-section and the actual coefficient arrow. -/
namespace BiranII.OriginalFirstPhysicalSecondSelectedAffineGraph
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

private theorem cancelSelectedTarget
    {C B S X U P : Scheme.{u}}
    (z : C ⟶ B) (α : C ⟶ S) (v₀ : B ⟶ X) (m₀ : S ⟶ X)
    (j : U ⟶ X) [Mono j] (l : B ⟶ U) (s : S ⟶ U) (η : U ⟶ P) (γ : S ⟶ P)
    (Hraw : IsPullback z α v₀ m₀)
    (hl : l ≫ j = v₀) (hm : s ≫ j = m₀)
    (Hsel : IsPullback s (𝟙 S) η γ) :
    IsPullback z α (l ≫ η) γ := by
  have Houter : IsPullback z (α ≫ 𝟙 S) (l ≫ j) (s ≫ j) := by
    rw [Category.comp_id, hl, hm]
    exact Hraw
  have hcomm : z ≫ l = α ≫ s := (cancel_mono j).mp (by
    simpa only [Category.assoc, hl, hm] using Hraw.w)
  have Hbottom : IsPullback s (𝟙 S) j (s ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have Htop : IsPullback z α l s := Houter.of_bot hcomm Hbottom
  simpa only [Category.comp_id] using Htop.paste_vert Hsel

/-- Read the genuine own marked top-section square through the same selected
branch of the original family before the affine principal coefficient change. -/
theorem actual_second_affine_selected_mark_graph_over_original
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ S := D.ι
    let X : Scheme.{u} := pullback pX inc
    let xD : X ⟶ X₀ := pullback.fst pX inc
    let _pD : X ⟶ D.toScheme := pullback.snd pX inc
    let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let cR : Spec P ⟶ S := Spec.map
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
    ∀ (V : X.affineOpens) (a : Σ i, Marks i),
      let mm : D.toScheme ⟶ X := q t r M D a
      let m₀ : S ⟶ X₀ := m t r M a
      let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
      let B : CommRingCat.{u} := Γ(X, V.val)
      let vv : Spec B ⟶ X := (show IsAffineOpen V.val from V.property).fromSpec
      let α : Spec C ⟶ S := D.toScheme.isoSpec.inv ≫ inc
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
          IsPullback zz α eR γR ∧ eR ≫ cR = Spec.map cV ≫ α := by
  intro S X₀ pX inc X xD pD P cR V a mm m₀ C B vv α hwhole U j hOpen sU etaU dir
    γR hV hSame hSelected hBase hRange l eR zz cV
  have Hraw : IsPullback zz α (vv ≫ xD) m₀ :=
    actual_second_affine_own_mark_spec_cartesian_over_original (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M D V a hwhole
  have hl : l ≫ j = vv ≫ xD := IsOpenImmersion.lift_fac j (vv ≫ xD) _
  have Hgraph : IsPullback zz α eR γR :=
    cancelSelectedTarget zz α (vv ≫ xD) m₀ j l sU etaU γR Hraw hl hSame hSelected
  let iAff : D.toScheme ≅ Spec C := D.toScheme.isoSpec
  have hCoeff : Spec.map cV = vv ≫ pD ≫ iAff.hom := Spec.map_preimage _
  have hcancel : (vv ≫ pD ≫ iAff.hom) ≫ α = vv ≫ pD ≫ inc := by
    change (vv ≫ pD ≫ iAff.hom) ≫ (iAff.inv ≫ inc) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hRight : Spec.map cV ≫ α = vv ≫ pD ≫ inc :=
    (congrArg (fun (v₀ : Spec B ⟶ Spec C) => v₀ ≫ α) hCoeff).trans hcancel
  have hSquare : xD ≫ pX = pD ≫ inc := pullback.condition
  refine ⟨Hgraph, ?_⟩
  calc
    eR ≫ cR = l ≫ etaU ≫ cR := Category.assoc l etaU cR
    _ = l ≫ j ≫ pX :=
      congrArg (fun (v₀ : U ⟶ S) => l ≫ v₀) hBase
    _ = (l ≫ j) ≫ pX := (Category.assoc l j pX).symm
    _ = (vv ≫ xD) ≫ pX :=
      congrArg (fun (v₀ : Spec B ⟶ X₀) => v₀ ≫ pX) hl
    _ = vv ≫ pD ≫ inc :=
      (Category.assoc vv xD pX).trans
        (congrArg (fun (v₀ : X ⟶ S) => vv ≫ v₀) hSquare)
    _ = Spec.map cV ≫ α := hRight.symm

end
end BiranII.OriginalFirstPhysicalSecondSelectedAffineGraph
