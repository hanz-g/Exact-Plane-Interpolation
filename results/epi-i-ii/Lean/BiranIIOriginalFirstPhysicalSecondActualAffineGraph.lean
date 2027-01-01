import BiranIIOriginalFirstPhysicalSecondOwnMarkSplit
import BiranIIOriginalPrincipalRatioGraph

/-! The selected graph on the same original affine top ring. The input over
Spec R is precisely the mark square of the original selected branch; the
affine graph over Γ(D, ⊤) is constructed by the coefficient pullback. -/
namespace BiranII.OriginalFirstPhysicalSecondActualAffineGraph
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPrincipalRatioGraph BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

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

private theorem graphCoeffEval (C : CommRingCat.{u}) (axis : Fin 2 → C) :
    graphCoeffArrow C ≫ graphEvalArrow C axis = 𝟙 C := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.eval axis (MvPolynomial.C x) = x
  exact MvPolynomial.eval_C x

theorem actual_second_own_affine_selected_graph_after_base_change
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let pX : pullback Pu (mu t) ⟶ S := pullback.snd Pu (mu t)
    let X : Scheme.{u} := pullback pX D.ι
    let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
    let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let Q : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) C)
    let uD : R →+* C := (originalPrincipalRatioCoeff D).hom
    let α : Spec C ⟶ S := D.toScheme.isoSpec.inv ≫ D.ι
    let mD : Spec Q ⟶ Spec P := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) uD))
    let cR : Spec P ⟶ S := Spec.map
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
    let cP : C ⟶ Q := graphCoeffArrow C
    let cD : Spec Q ⟶ Spec C := Spec.map cP
    ∀ (V : X.affineOpens) (a : Σ i, Marks i) (dir : Fin 2 → k),
      let mm : D.toScheme ⟶ X := q t r M D a
      let B : CommRingCat.{u} := Γ(X, V.val)
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t D V
      let slopes : Fin 2 → R := fun i => algebraMap k R (dir i)
      let γR : S ⟶ Spec P := Spec.map (CommRingCat.ofHom (MvPolynomial.eval slopes))
      let evD : Q ⟶ C := graphEvalArrow C (fun i => uD (slopes i))
      ∀ (hwhole : (⊤ : D.toScheme.Opens) ≤ mm ⁻¹ᵁ V.val),
        let z : Spec C ⟶ Spec B := Spec.map (mm.appLE V.val ⊤ hwhole)
        ∀ (eR : Spec B ⟶ Spec P)
          (_hR : IsPullback z α eR γR) (hc : eR ≫ cR = Spec.map cV ≫ α),
          let HC : IsPullback mD cD cR α :=
            actual_original_principal_ratio_coefficient_cartesian (k := k) t D
          let eD : Spec B ⟶ Spec Q := HC.lift eR (Spec.map cV) hc
          let φ : MvPolynomial (Fin 2) C →+* B := (Spec.preimage eD).hom
          IsPullback z (Spec.map (𝟙 C)) (Spec.map (CommRingCat.ofHom φ)) (Spec.map evD) ∧
            φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom ∧
            Spec.map (CommRingCat.ofHom φ) ≫ mD = eR := by
  intro S pX X C P Q uD α mD cR cP cD V a dir mm B cV slopes γR evD hwhole z eR hR hc HC eD φ
  let γD : Spec C ⟶ Spec Q := Spec.map evD
  have HG : IsPullback γD α mD γR :=
    actual_original_principal_ratio_graph_cartesian (k := k) t D slopes
  have hm : eD ≫ mD = eR := HC.lift_fst eR (Spec.map cV) hc
  have hcoeff : eD ≫ cD = Spec.map cV := HC.lift_snd eR (Spec.map cV) hc
  have hz : cV ≫ mm.appLE V.val ⊤ hwhole = 𝟙 C :=
    actual_second_own_affine_mark_eval_split (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      t r M D V a hwhole
  have hzSpec : z ≫ Spec.map cV = 𝟙 (Spec C) :=
    (Spec.map_comp cV (mm.appLE V.val ⊤ hwhole)).symm.trans
      ((congrArg Spec.map hz).trans (Spec.map_id C))
  have hEval : cP ≫ evD = 𝟙 C := graphCoeffEval C (fun i => uD (slopes i))
  have hEvalSpec : γD ≫ cD = 𝟙 (Spec C) :=
    (Spec.map_comp cP evD).symm.trans ((congrArg Spec.map hEval).trans (Spec.map_id C))
  have hcomm : z ≫ eD = γD := by
    apply HC.hom_ext
    · calc
        (z ≫ eD) ≫ mD = z ≫ eR := by rw [Category.assoc, hm]
        _ = α ≫ γR := hR.w
        _ = γD ≫ mD := HG.w.symm
    · calc
        (z ≫ eD) ≫ cD = z ≫ Spec.map cV := by rw [Category.assoc, hcoeff]
        _ = 𝟙 (Spec C) := hzSpec
        _ = γD ≫ cD := hEvalSpec.symm
  have Houter : IsPullback z ((𝟙 (Spec C)) ≫ α) (eD ≫ mD) γR := by
    rw [Category.id_comp, hm]
    exact hR
  have Hgraph : IsPullback z (𝟙 (Spec C)) eD γD :=
    Houter.of_bot (hcomm.trans (Category.id_comp _).symm) HG
  have hφ : Spec.map (CommRingCat.ofHom φ) = eD := by
    change Spec.map (Spec.preimage eD) = eD
    exact Spec.map_preimage eD
  have hRing : cP ≫ CommRingCat.ofHom φ = cV := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ]
    exact hcoeff
  have hRing' : φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom := by
    have hh := (CommRingCat.hom_comp cP (CommRingCat.ofHom φ)).symm.trans
      (congrArg CommRingCat.Hom.hom hRing)
    change φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = cV.hom at hh
    exact hh
  have hGraphLiteral : IsPullback z (Spec.map (𝟙 C)) (Spec.map (CommRingCat.ofHom φ)) (Spec.map evD) := by
    rw [Spec.map_id, hφ]
    exact Hgraph
  have hOriginal : Spec.map (CommRingCat.ofHom φ) ≫ mD = eR := by rw [hφ]; exact hm
  exact ⟨hGraphLiteral, hRing', hOriginal⟩

end
end BiranII.OriginalFirstPhysicalSecondActualAffineGraph
