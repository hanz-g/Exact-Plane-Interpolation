import BiranIIOriginalSecondOwnAffineReesParameterCutGraded
import BiranIIOriginalSecondOwnAffineReesParameterCutKernel
import BiranIISecondReesQuotientTensorWitness

/-! Canonical scalar base-change certificate on the actual second Rees
ring before invoking projective base change; no assumption τ=0 is flat. -/
namespace BiranII.OriginalSecondOwnAffineReesParameterCutBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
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





open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalSecondOwnAffineReesParameterCutMap reesAlgebra

open BiranII.OriginalSecondOwnAffineReesParameterCutGraded BiranII.OriginalSecondOwnAffineReesParameterCutKernel BiranII.SecondReesQuotientTensorWitness

theorem actual_original_second_own_affine_rees_parameter_cut_isBaseChange
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E V
      let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
      let f : B →+* (B ⧸ JB) := Ideal.Quotient.mk JB
      let g : reesAlgebra J2 →+* reesAlgebra (J2.map f) :=
        actualOriginalSecondOwnAffineReesParameterCutMap (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let G : grade J2 →+*ᵍ grade (J2.map f) :=
        actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let _ : Algebra B (reesAlgebra (J2.map f)) :=
        ((algebraMap (B ⧸ JB) (reesAlgebra (J2.map f))).comp f).toAlgebra
      let _ : IsScalarTower B (B ⧸ JB) (reesAlgebra (J2.map f)) :=
        IsScalarTower.of_algebraMap_eq' rfl
      let gA : reesAlgebra J2 →ₐ[B] reesAlgebra (J2.map f) :=
        { toRingHom := g
          commutes' := fun b => by
            obtain ⟨heq, hCoeff⟩ := actual_original_second_own_affine_rees_cut_coefficients (π := π)
              (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) t r M E V
            have h : G.toRingHom (algebraMap B (reesAlgebra J2) b) =
                algebraMap (B ⧸ JB) (reesAlgebra (J2.map f)) (f b) := hCoeff b
            rw [show G.toRingHom = g from heq] at h
            exact h }
      ∀ (_hreg : ∀ n : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ n) (cV.hom (uE t)))),
        IsBaseChange (B ⧸ JB) gA.toLinearMap := by
  intro S X₀ pX X' C uE V B cV J2 JB f g G _hAlg _hTower gA hreg
  have hsurj : Function.Surjective gA :=
    actual_original_second_own_affine_rees_parameter_cut_surjective (π := π)
      (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E V
  have hKer : RingHom.ker g = Ideal.span
      ({algebraMap B (reesAlgebra J2) (cV.hom (uE t))} : Set (reesAlgebra J2)) :=
    actual_original_second_own_affine_rees_parameter_cut_kernel (π := π)
      (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E V hreg
  have hIMap : JB.map (algebraMap B (reesAlgebra J2)) = Ideal.span
      ({algebraMap B (reesAlgebra J2) (cV.hom (uE t))} : Set (reesAlgebra J2)) := by
    change (Ideal.span ({cV.hom (uE t)} : Set B)).map _ = _
    rw [Ideal.map_span, Set.image_singleton]
  exact isBaseChange_of_surjective_exact_extended_kernel JB gA hsurj (hKer.trans hIMap.symm)

end
end BiranII.OriginalSecondOwnAffineReesParameterCutBaseChange
