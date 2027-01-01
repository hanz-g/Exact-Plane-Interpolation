import EPIPaperICommonNormalPencilEuler093
import EPI.NormalArcLine
import EPI.NormalTangent
import EPIExtensionTwist

/-! Paper I, Section 2. Transverse arcs and transport of the ordered Euler row across an equivalence. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K]

section
/-! A straight marked arc with prescribed velocity class. -/
open EPI.Incidence.Marked EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet
variable (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩))
include hBasis

/-- A normalized non-lifting arc for every ordered pencil. The comparison
with an ambient extension is isolated as an equality of its unit class. -/
theorem transverse (v : Ten → K × K) (F : R K) :
    let _ : (EPIPaperI.OriginalBinaryHomTwistedSections.J K).Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ (T : Motion K →ₗ[K] Cohomology (L K (-4)) 1), Function.Surjective T →
      (∀ w : Motion K, T w = 0 ↔ sexticLift v F w) →
      ∃ w : Motion K, ¬ sexticLift v F w ∧
        (∀ {k : Type u} [Field k] {σ : PowerSeries K →+* k} (inj : Function.Injective σ),
            ArcMotion (seriesArc inj) v (linearArc σ v w) w) ∧
        T w = unitClass (eulerRow Q₀ Q₁ h₀ h₁ hCover) ∧
        ∀ R : NormalRow K, unitClass R = T w →
          (∃ e : R.E ≅ Balanced K, R.i ≫ e.hom = eulerLeft Q₀ Q₁ h₀ h₁ ∧
            e.hom ≫ eulerRight Q₀ Q₁ h₀ h₁ = R.p) ∧ realizes Q₀ Q₁ h₀ h₁ R := by
  intro overK T onto lifts
  obtain ⟨w,hw⟩ := onto (unitClass (eulerRow Q₀ Q₁ h₀ h₁ hCover))
  refine ⟨w,fun h => eulerRow_ne Q₀ Q₁ h₀ h₁ hCover (hw.symm.trans ((lifts w).mpr h)),
    fun {_} _ {_} inj => line_motion inj v w,hw,?_⟩
  intro R h
  exact ⟨normalized_balance Q₀ Q₁ h₀ h₁ hCover R (h.trans hw),
    normalized_image Q₀ Q₁ h₀ h₁ hCover hBasis R (h.trans hw)⟩
end

section
/-! An ordered sequence can be prescribed upstairs with its two end identifications. -/
universe c d c' d'
variable {C : Type c} [Category.{c'} C] [Abelian C] {D : Type d} [Category.{d'} D] [Abelian D]
  {A B : C} {X Y : D} (F : C ≌ D) (a : X ≅ F.functor.obj A) (b : Y ≅ F.functor.obj B)

/-- Read a conormal row on the parametrization, after twisting by
the normal line and fixing both end identifications. -/
def onCurve (R : ExtRow A B) : ExtRow X Y := by
  let i := a.hom ≫ F.functor.map R.i
  let p := F.functor.map R.p ≫ b.inv
  have z : i ≫ p = 0 := by
    unfold i p
    rw [Category.assoc,← Category.assoc (F.functor.map R.i),
      ← Functor.map_comp,R.w,Functor.map_zero,zero_comp,comp_zero]
  let t : ShortComplex.mk i p z ≅ R.sc.map F.functor :=
    ShortComplex.isoMk a (Iso.refl _) b
      (by exact (Category.comp_id i).symm)
      (by change 𝟙 _ ≫ F.functor.map R.p = p ≫ b.hom
          unfold p
          rw [Category.id_comp,Category.assoc,b.inv_hom_id,Category.comp_id])
  exact ⟨_,i,p,z,ShortComplex.shortExact_of_iso t.symm (R.short.map_of_exact F.functor)⟩

theorem onCurve_surjective (S : ExtRow X Y) :
    ∃ R : ExtRow A B, (onCurve F a b R).Same S := by
  obtain ⟨R,e,u,v⟩ := ExtRow.untwist F S.sc a b S.short
  refine ⟨R,ExtRow.Same.symm ⟨e,u,?_⟩⟩
  change e.hom ≫ F.functor.map R.p ≫ b.inv = S.sc.g
  rw [← Category.assoc,v,Category.assoc,b.hom_inv_id,Category.comp_id]
end

section
/-! Equivalence preserves the two fixed arrows and a splitting. -/
universe c d c' d'
variable {C : Type c} [Category.{c'} C] [Abelian C] {D : Type d} [Category.{d'} D] [Abelian D]
  {A B : C} {X Y : D} (F : C ≌ D) (a : X ≅ F.functor.obj A) (b : Y ≅ F.functor.obj B)

theorem onCurve_same {R S : ExtRow A B} (h : R.Same S) :
    (onCurve F a b R).Same (onCurve F a b S) := by
  obtain ⟨e,hi,hp⟩ := h
  refine ⟨F.functor.mapIso e,?_,?_⟩
  · change (a.hom ≫ F.functor.map R.i) ≫ F.functor.map e.hom = a.hom ≫ F.functor.map S.i
    rw [Category.assoc,← Functor.map_comp,hi]
  · change F.functor.map e.hom ≫ F.functor.map S.p ≫ b.inv = F.functor.map R.p ≫ b.inv
    rw [← Category.assoc,← Functor.map_comp,hp]

theorem onCurve_split (R : ExtRow A B) (h : ∃ r : B ⟶ R.E, r ≫ R.p = 𝟙 B) :
    ∃ r : Y ⟶ (onCurve F a b R).E, r ≫ (onCurve F a b R).p = 𝟙 Y := by
  obtain ⟨r,hr⟩ := h
  refine ⟨b.hom ≫ F.functor.map r,?_⟩
  change (b.hom ≫ F.functor.map r) ≫ F.functor.map R.p ≫ b.inv = 𝟙 Y
  rw [Category.assoc,← Category.assoc (F.functor.map r),← Functor.map_comp,hr,
    F.functor.map_id,Category.id_comp,b.hom_inv_id]
end

section
/-! Prescribe a nonsplit source row, without identifying two cohomological coordinates. -/
universe c c'
variable {C : Type c} [Category.{c'} C] [Abelian C] {A B : C}
  (F : C ≌ (EPIPaperI.OriginalBinaryHomTwistedSections.J K).Modules) (a : L K (-4) ≅ F.functor.obj A) (b : O K ≅ F.functor.obj B)
  (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩))
include hCover hBasis

theorem prescribe :
    ∃ R : ExtRow A B, (¬ ∃ r : B ⟶ R.E, r ≫ R.p = 𝟙 B) ∧
      ∀ S : ExtRow A B, S.Same R →
        let N := onCurve F a b S
        (∃ e : N.E ≅ Balanced K, N.i ≫ e.hom = eulerLeft Q₀ Q₁ h₀ h₁ ∧
            e.hom ≫ eulerRight Q₀ Q₁ h₀ h₁ = N.p) ∧ realizes Q₀ Q₁ h₀ h₁ N := by
  let E := eulerRow Q₀ Q₁ h₀ h₁ hCover
  obtain ⟨R,h⟩ := onCurve_surjective F a b E
  refine ⟨R,?_,?_⟩
  · intro split
    have t := onCurve_split F a b R split
    obtain ⟨e,_,ep⟩ := h
    obtain ⟨s,hs⟩ := t
    apply eulerRow_ne Q₀ Q₁ h₀ h₁ hCover
    apply (ExtRow.boundary_zero_iff (F:=CategoryTheory.Equivalence.refl)
      (Iso.refl (O K)) E).mpr
    exact ⟨s ≫ e.hom,(Category.assoc s e.hom E.p).trans ((congrArg (fun f => s ≫ f) ep).trans hs)⟩
  · intro S k
    have p := (onCurve_same F a b k).trans h
    have t : unitClass (onCurve F a b S) = unitClass E :=
      (ExtRow.same_iff (F:=CategoryTheory.Equivalence.refl)
        (Iso.refl (O K)) (onCurve F a b S) E).mp p
    exact ⟨p,normalized_image Q₀ Q₁ h₀ h₁ hCover hBasis (onCurve F a b S) t⟩
end

end
end EPI.Incidence.Coble.NormalPencil
