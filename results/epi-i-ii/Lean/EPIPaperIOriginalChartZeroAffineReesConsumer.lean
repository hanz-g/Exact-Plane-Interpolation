import EPIPaperIActualPlaneChartZeroSectionReadback
import EPI.ReesCoefficient
import EPI.ActualMarked

/-! Consumer only: the given original morphism π on its actual full X₀
preimage. The geometric chart iso, its actual square over Proj, and the
ideal-image equality are explicit inputs, not newly declared geometry. -/

open AlgebraicGeometry CategoryTheory Opposite LinearMap
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalChartZeroAffineReesConsumer

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback

noncomputable section
universe u
variable {K : Type u} [Field K] {ι : Type*}
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev preimage₀ {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) := π ⁻¹ᵁ originalOpen K

abbrev affineRees (p : ι → K × K) :=
  EPI.ChartExtension.blowup (EPI.MarkedCenter.center p)

abbrev affineπ (p : ι → K × K) : affineRees p ⟶ affinePlane K :=
  BiranII.reesProjToBaseSpec (EPI.MarkedCenter.center p)

def originalOpenCoefficient (a : Γ(originalPlane K, originalOpen K)) : Poly₂ K :=
  (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).hom.hom
    (((parameterization K).appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom a)

section ActualPreimage

variable {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (p : ι → K × K)
  (e : (preimage₀ π).toScheme ≅ affineRees p)

/-- The actual open arrow from the supplied affine Rees presentation into Y. -/
def affineIntoOriginal : affineRees p ⟶ Y :=
  e.inv ≫ (preimage₀ π).ι

/-- Canonical Γ isomorphism: first restrict along the actual open subscheme,
then along the inverse of the supplied chart iso. -/
def chartΓIso : Γ(Y, preimage₀ π) ≅ Γ(affineRees p, ⊤) :=
  (preimage₀ π).topIso.symm ≪≫ (Scheme.Γ.mapIso e.op).symm

theorem affineIntoOriginal_top :
    ⊤ ≤ (affineIntoOriginal π p e) ⁻¹ᵁ preimage₀ π := by
  have h : (affineIntoOriginal π p e) ⁻¹ᵁ preimage₀ π = ⊤ := by
    rw [affineIntoOriginal, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top]
  exact h.ge

theorem chartΓIso_hom :
    (chartΓIso π p e).hom =
      (affineIntoOriginal π p e).appLE (preimage₀ π) ⊤ (affineIntoOriginal_top π p e) := by
  let W := preimage₀ π
  have hW : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := (Scheme.Opens.ι_preimage_self W).ge
  have hι : W.ι.appLE W ⊤ hW = W.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    exact congrArg Y.presheaf.map (Subsingleton.elim _ _)
  have hE : e.inv.appLE ⊤ ⊤ le_top = e.inv.appTop := e.inv.appLE_eq_app
  change W.topIso.inv ≫ e.inv.appTop = (e.inv ≫ W.ι).appLE W ⊤ _
  rw [← hι, ← hE]
  exact Scheme.Hom.appLE_comp_appLE e.inv W.ι W ⊤ ⊤ hW le_top

private theorem same_appLE {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (U : Z.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

/-- On the actual X₀ full inverse image, ambient Γ pullback is the affine
Rees coefficient map, using the given original geometric square. -/
theorem ambient_square
    (hπ : (affineIntoOriginal π p e) ≫ π = affineπ p ≫ parameterization K)
    (a : Γ(originalPlane K, originalOpen K)) :
    (chartΓIso π p e).hom.hom ((π.app (originalOpen K)).hom a) =
      EPI.ChartExtension.coefficient (EPI.MarkedCenter.center p) (originalOpenCoefficient a) := by
  let j := affineIntoOriginal π p e
  let U := originalOpen K
  let W := preimage₀ π
  let q := affineπ p
  let τ := parameterization K
  let Riso := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  have hj := affineIntoOriginal_top π p e
  have hL : (⊤ : (affineRees p).Opens) ≤ (j ≫ π) ⁻¹ᵁ U := by
    change ⊤ ≤ j ⁻¹ᵁ W
    exact hj
  have hR : (⊤ : (affineRees p).Opens) ≤ (q ≫ τ) ⁻¹ᵁ U := hπ ▸ hL
  have hLeft : π.app U ≫ (chartΓIso π p e).hom = (j ≫ π).appLE U ⊤ hL := by
    rw [π.app_eq_appLE, chartΓIso_hom]
    exact Scheme.Hom.appLE_comp_appLE j π U W ⊤ le_rfl hj
  have hMid : (j ≫ π).appLE U ⊤ hL = (q ≫ τ).appLE U ⊤ hR := same_appLE hπ U ⊤ hL hR
  have hRight : (q ≫ τ).appLE U ⊤ hR = τ.appLE U ⊤ (top_le_preimage_originalOpen K) ≫ q.appTop := by
    have hQ : q.appLE ⊤ ⊤ le_top = q.appTop := q.appLE_eq_app
    rw [← hQ]
    exact (Scheme.Hom.appLE_comp_appLE q τ U ⊤ ⊤ (top_le_preimage_originalOpen K) le_top).symm
  have hValue : (chartΓIso π p e).hom.hom ((π.app U).hom a) =
      q.appTop.hom ((τ.appLE U ⊤ (top_le_preimage_originalOpen K)).hom a) :=
    congrArg (fun z : Γ(originalPlane K, U) ⟶ Γ(affineRees p, ⊤) => z.hom a)
      (hLeft.trans (hMid.trans hRight))
  have hRecover : Riso.inv.hom (originalOpenCoefficient a) =
      (τ.appLE U ⊤ (top_le_preimage_originalOpen K)).hom a :=
    congrArg (fun z : Γ(affinePlane K, ⊤) ⟶ Γ(affinePlane K, ⊤) =>
      z.hom ((τ.appLE U ⊤ (top_le_preimage_originalOpen K)).hom a)) Riso.hom_inv_id
  have hSpec := DFunLike.congr_fun
    (EPI.ChartExtension.coefficient_spec (EPI.MarkedCenter.center p)) (originalOpenCoefficient a)
  exact hValue.trans ((congrArg q.appTop.hom hRecover.symm).trans hSpec.symm)

variable (n : ι → ℕ) (J : Y.IdealSheafData)

/-- The necessary geometric ideal comparison, written inside the actual
ambient rings rather than as an abstract equality of dimensions. -/
def IdealImageCompatibility : Prop :=
  (J.sections (preimage₀ π)).map (chartΓIso π p e).hom.hom = (EPI.MarkedCenter.sheaf n p).sections ⊤

private theorem ambient_bijective :
    Function.Bijective (chartΓIso π p e).hom.hom :=
  ConcreteCategory.bijective_of_isIso (chartΓIso π p e).hom

theorem ideal_membership_transport (hI : IdealImageCompatibility π p e n J)
    (s : Γ(Y, preimage₀ π)) :
    s ∈ J.sections (preimage₀ π) ↔
      (chartΓIso π p e).hom.hom s ∈ (EPI.MarkedCenter.sheaf n p).sections ⊤ := by
  change (J.sections (preimage₀ π)).map (chartΓIso π p e).hom.hom =
    (EPI.MarkedCenter.sheaf n p).sections ⊤ at hI
  rw [← hI]
  constructor
  · exact Ideal.mem_map_of_mem _
  · intro hs
    obtain ⟨t,ht,he⟩ := (Ideal.mem_map_iff_of_surjective (chartΓIso π p e).hom.hom
      (ambient_bijective π p e).2).mp hs
    exact (ambient_bijective π p e).1 he ▸ ht

private def affineIdealSubtypeMap (hI : IdealImageCompatibility π p e n J) :
    J.sections (preimage₀ π) → (EPI.MarkedCenter.sheaf n p).sections ⊤ :=
  fun s => ⟨(chartΓIso π p e).hom.hom s.val, (ideal_membership_transport π p e n J hI s.val).mp s.property⟩

private theorem affineIdealSubtypeMap_bijective (hI : IdealImageCompatibility π p e n J) :
    Function.Bijective (affineIdealSubtypeMap π p e n J hI) := by
  refine ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext ((ambient_bijective π p e).1 (congrArg Subtype.val h))
  · intro t
    obtain ⟨s,hs⟩ := (ambient_bijective π p e).2 t.val
    refine ⟨⟨s,(ideal_membership_transport π p e n J hI s).mpr (hs.symm ▸ t.property)⟩, ?_⟩
    exact Subtype.ext hs

/-- Actual ideal Γ transport, constructed canonically from the real
ambient Γ isomorphism and the assumed geometric ideal-image equality. -/
def idealΓEquiv (hI : IdealImageCompatibility π p e n J) :
    Γ(J.sheaf, preimage₀ π) ≃ Γ((EPI.MarkedCenter.sheaf n p).sheaf, ⊤) :=
  (J.sheafSectionsEquiv (preimage₀ π)).toEquiv.trans
    ((Equiv.ofBijective (affineIdealSubtypeMap π p e n J hI)
      (affineIdealSubtypeMap_bijective π p e n J hI)).trans
        (((EPI.MarkedCenter.sheaf n p).sheafSectionsEquiv ⊤).symm.toEquiv))

/-- Explicit inclusion square into the actual structure rings. -/
theorem idealΓEquiv_inclusion (hI : IdealImageCompatibility π p e n J)
    (s : Γ(J.sheaf, preimage₀ π)) :
    Scheme.Modules.Hom.app (EPI.MarkedCenter.sheaf n p).sheafι ⊤ (idealΓEquiv π p e n J hI s) =
      (chartΓIso π p e).hom.hom (Scheme.Modules.Hom.app J.sheafι (preimage₀ π) s) :=
  rfl

variable [Fintype ι]

/-- Consume the old exact arbitrary-weight kernel theorem. No new Hasse
calculation, no projective π construction, and no global extension claim. -/
theorem original_coefficient_mem_iff_atSites
    (hπ : (affineIntoOriginal π p e) ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p) (D : ℕ)
    (a : Γ(originalPlane K, originalOpen K)) (c : BiranII.Lower K (D + 1))
    (ha : originalOpenCoefficient a = EPI.PolynomialJet.polynomial K (D + 1) c) :
    (π.app (originalOpen K)).hom a ∈ J.sections (preimage₀ π) ↔
      BiranII.atSites n p (D + 1) c = 0 := by
  refine (ideal_membership_transport π p e n J hI _).trans ?_
  rw [ambient_square π p e hπ a, ha]
  exact EPI.MarkedCenter.same_jet n p hp c

end ActualPreimage
end
end EPIPaperI.OriginalChartZeroAffineReesConsumer
