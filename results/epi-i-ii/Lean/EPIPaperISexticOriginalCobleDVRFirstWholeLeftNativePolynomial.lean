import EPIPaperISexticOriginalCobleDVRSecondSelectedSections
import EPIPaperISexticOriginalCobleDVRReesAwayCoefficientCut

/-! A single actual polynomial section on the first family's true
left open underlies both the canonical conductor chart and each
shifted marked chart. The equality holds before any τ reduction. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev G := reesAlgebra.grade (J K v)
private abbrev L := originalCobleDVRFirstLeft K v
private abbrev Y := originalCobleDVRFirstGlued K v
abbrev originalCobleDVRFirstWholeLeftOpen : (Y K v).Opens := L K v ''ᵁ ⊤
private abbrev W := originalCobleDVRFirstWholeLeftOpen K v

def originalCobleDVRFirstWholeLeftNativePolynomial (p : Plane K) : Γ(Y K v,W K v) :=
  ((L K v).appIso ⊤).inv
    ((originalCobleDVRLeftProjection K v).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv p))

theorem originalCobleDVRFirstWholeLeftNativePolynomial_read_native
    (d : reesAlgebra (J K v)) (hd : d ∈ G K v 1)
    (U : (Y K v).affineOpens)
    (hU : U.val = L K v ''ᵁ Proj.basicOpen (G K v) d)
    (hW : U.val ≤ W K v) (p : Plane K) :
    let B := CommRingCat.of (Away (G K v) d)
    let f := recoveredCobleDVRNativeSelectedChart K v d hd
    let r := (Y K v).presheaf.map (homOfLE hW).op
    (Scheme.ΓSpecIso B).hom ((f.appLE U.val ⊤
      (recoveredCobleDVRNativeSelectedChart_top_le K v d hd U hU))
      (r (originalCobleDVRFirstWholeLeftNativePolynomial K v p))) =
      originalCobleDVRReesAwayCoeff K v d p := by
  let j := L K v
  let B := CommRingCat.of (Away (G K v) d)
  let a := Proj.awayι (G K v) d hd Nat.zero_lt_one
  let f := recoveredCobleDVRNativeSelectedChart K v d hd
  let π := originalCobleDVRLeftProjection K v
  let W₀ := W K v
  let b := (j.appIso (⊤ : (Proj (G K v)).Opens)).hom
  let β : CommRingCat.of (Plane K) ⟶ B :=
    CommRingCat.ofHom (originalCobleDVRReesAwayCoeff K v d)
  have hjW : (⊤ : (Proj (G K v)).Opens) ≤ j ⁻¹ᵁ W₀ :=
    (j.preimage_image_eq (⊤ : (Proj (G K v)).Opens)).ge
  have hf : (⊤ : (Spec B).Opens) ≤ f ⁻¹ᵁ U.val :=
    recoveredCobleDVRNativeSelectedChart_top_le K v d hd U hU
  let hA : (⊤ : (Spec B).Opens) ≤ a ⁻¹ᵁ (⊤ : (Proj (G K v)).Opens) := a.preimage_top.symm.le
  let r := (Y K v).presheaf.map (homOfLE hW).op
  let fU := f.appLE U.val ⊤ hf
  have hcomp : r ≫ fU = b ≫ a.appTop := by
    have h₀ : b = j.appLE W₀ ⊤ hjW := j.appIso_hom' ⊤
    have h₁ : a.appLE ⊤ ⊤ hA = a.appTop := a.appLE_eq_app
    have h₂ := f.map_appLE hf (homOfLE hW).op
    have h₃ := Scheme.Hom.appLE_comp_appLE a j W₀ ⊤ ⊤ hjW hA
    exact h₂.trans (h₃.symm.trans ((congrArg (fun k => k ≫ a.appLE ⊤ ⊤ hA) h₀.symm).trans
      (congrArg (fun k => b ≫ k) h₁)))
  let eP := Scheme.ΓSpecIso (CommRingCat.of (Plane K))
  let eB := Scheme.ΓSpecIso B
  have hπ : π = Proj.toSpecCoeff (R := Plane K) (G K v) := by
    have h0 : (reesAlgebra.gradeZeroEquiv (J K v)).toRingHom = algebraMap (Plane K) (G K v 0) :=
      RingHom.ext (reesAlgebra.gradeZeroEquiv_apply (J K v))
    change Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv (J K v)).toRingHom) =
      Proj.toSpecZero (G K v) ≫ Spec.map (CommRingCat.ofHom (algebraMap (Plane K) (G K v 0)))
    rw [h0]
  have hAπ : a ≫ π = Spec.map β :=
    (congrArg (fun k => a ≫ k) hπ).trans (Proj.awayι_toSpecCoeff (G K v) hd Nat.zero_lt_one)
  have hread : π.appTop ≫ a.appTop ≫ eB.hom = eP.hom ≫ β := by
    rw [← Category.assoc,← Scheme.Hom.comp_appTop,hAπ]
    exact Scheme.ΓSpecIso_naturality β
  let F := originalCobleDVRFirstWholeLeftNativePolynomial K v p
  have hbtn : b F = π.appTop (eP.inv p) := (j.appIso ⊤).inv_hom_id_apply _
  have hx : fU (r F) = a.appTop (b F) := ConcreteCategory.congr_hom hcomp F
  exact (congrArg eB.hom hx).trans ((congrArg (fun z => eB.hom (a.appTop z)) hbtn).trans
    ((ConcreteCategory.congr_hom hread (eP.inv p)).trans (congrArg β (eP.inv_hom_id_apply p))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
