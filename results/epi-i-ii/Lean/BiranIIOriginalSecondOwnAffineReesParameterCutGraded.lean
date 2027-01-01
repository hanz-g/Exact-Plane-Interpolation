import BiranIIOriginalSecondOwnAffineReesParameterCutMap
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Literal degree preservation and unchanged coefficient map for the actual
second Rees specialization along the same original τ. -/
namespace BiranII.OriginalSecondOwnAffineReesParameterCutGraded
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

noncomputable def actualOriginalSecondOwnAffineReesParameterCutGraded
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
      let _g : reesAlgebra J2 →+* reesAlgebra (J2.map f) :=
        actualOriginalSecondOwnAffineReesParameterCutMap (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      grade J2 →+*ᵍ grade (J2.map f) := by
  intro S X₀ pX X' C uE V B cV J2 JB f g
  refine { toRingHom := g, map_mem := ?_ }
  intro n p₀ hp₀
  obtain ⟨b, hb, hp⟩ := reesAlgebra.mem_grade_iff.mp hp₀
  have hb' : f b ∈ (J2.map f) ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hb
  refine reesAlgebra.mem_grade_iff.mpr ⟨f b, hb', ?_⟩
  change Polynomial.monomial n (f b) = (g p₀).val
  rw [actual_original_second_own_affine_rees_parameter_cut_map_readback (π := π)
    (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M E V p₀, ← hp, Polynomial.map_monomial]

theorem actual_original_second_own_affine_rees_cut_coefficients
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
      G.toRingHom = g ∧
      ∀ b : B, G (algebraMap B (reesAlgebra J2) b) =
        algebraMap (B ⧸ JB) (reesAlgebra (J2.map f)) (f b) := by
  intro S X₀ pX X' C uE V B cV J2 JB f g G
  refine ⟨rfl, ?_⟩
  intro b
  apply Subtype.ext
  change (g (algebraMap B (reesAlgebra J2) b)).val = Polynomial.C (f b)
  rw [actual_original_second_own_affine_rees_parameter_cut_map_readback (π := π)
    (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M E V]
  exact Polynomial.map_C f

end
end BiranII.OriginalSecondOwnAffineReesParameterCutGraded
