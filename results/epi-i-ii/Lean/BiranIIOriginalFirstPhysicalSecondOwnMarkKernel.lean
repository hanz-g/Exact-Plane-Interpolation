import BiranIIOriginalFirstPhysicalSecondAffineRees

namespace BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
open BiranII.OriginalFirstPhysicalSecondAffineRees
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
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

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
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

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


local notation "zPar" => (parameterZero (k := k))

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalRosterSurfaceReadback
open BiranII.OriginalFirstPhysicalSigmaRoster BiranII.ClosedSectionRosterGoodOpen
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "f" t:arg => (pullback.snd Pu (mu t))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Z" t:arg D:arg => (pullback (f t) (Scheme.Opens.ι D))

local notation "J2" => (originalFirstPhysicalSecondAffineIdeal (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

private theorem ker_closed_missed_affine
    {L B : Scheme.{u}} (m₀ : L ⟶ B) [IsClosedImmersion m₀] (V : B.affineOpens)
    (hmiss : Disjoint (V.val : Set B) (Set.range m₀)) :
    RingHom.ker (m₀.app V.val).hom = ⊤ := by
  let K := m₀.ker
  have hsupport : (K.support : Set B) = Set.range m₀ :=
    (Scheme.Hom.support_ker m₀).trans m₀.isClosedEmbedding.isClosed_range.closure_eq
  have hspace : PrimeSpectrum.zeroLocus (K.ideal V : Set Γ(B, V.val)) = ∅ := by
    apply Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro y hy
    have hm : V.property.fromSpec y ∈ B.zeroLocus (U := V.val) (K.ideal V) ∩ V.val :=
      (Set.ext_iff.mp (V.property.fromSpec_image_zeroLocus (K.ideal V : Set Γ(B, V.val))) _).mp
        ⟨y, hy, rfl⟩
    have hS : V.property.fromSpec y ∈ (K.support : Set B) :=
      (Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) hm.2).mpr hm.1
    have hr : V.property.fromSpec y ∈ Set.range m₀ :=
      (congrArg (fun s : Set B => V.property.fromSpec y ∈ s) hsupport).mp hS
    exact (Set.disjoint_left.mp hmiss hm.2 hr).elim
  exact (Scheme.Hom.ker_apply m₀ V).symm.trans
    (PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp hspace)

theorem actual_second_affine_own_mark_kernel
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens) (a : Σ i, Marks i)
    (hmiss : ∀ b : Σ i, Marks i, b ≠ a →
      Disjoint (V.val : Set ↥(Z t D)) (Set.range (q t r M D b))) :
    J2 t r M D V = RingHom.ker (((q t r M D a).app V.val).hom) := by
  let B : Scheme.{u} := Z t D
  let K : (Σ i, Marks i) → Ideal Γ(B, V.val) :=
    fun b => RingHom.ker ((q t r M D b).app V.val).hom
  have hK (b : Σ i, Marks i) (hb : b ≠ a) : K b = ⊤ := by
    let _ : IsClosedImmersion (q t r M D b) :=
      actual_original_first_physical_sigma_open_mark_closed (π := π) (A := A) (v := v)
        (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
        (avoid := avoid) (owns := owns) t r M h0 D b
    exact ker_closed_missed_affine (q t r M D b) V (hmiss b hb)
  have he : J2 t r M D V = iInf K :=
    actual_original_first_physical_second_affine_ideal_readback (π := π) (A := A) (v := v)
      (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
      (avoid := avoid) (owns := owns) t r M h0 D V
  refine he.trans (le_antisymm (iInf_le K a) (le_iInf ?_))
  intro b
  by_cases hb : b = a
  · subst b
    exact le_rfl
  · exact (hK b hb).symm ▸ le_top

private theorem full_mark_ker_appLE {L B : Scheme.{u}} (g₀ : L ⟶ B) (U : B.Opens)
    (h : (⊤ : L.Opens) ≤ g₀ ⁻¹ᵁ U) :
    RingHom.ker (g₀.app U).hom = RingHom.ker (g₀.appLE U ⊤ h).hom := by
  let e : (g₀ ⁻¹ᵁ U) = (⊤ : L.Opens) := top_unique h
  let a₀ : (⊤ : L.Opens) ⟶ (g₀ ⁻¹ᵁ U) := CategoryTheory.homOfLE h
  let a := a₀.op
  have ha : a₀ = eqToHom e.symm := Subsingleton.elim _ _
  let _ : IsIso (L.presheaf.map a) := by
    change IsIso (L.presheaf.map a₀.op)
    rw [ha, eqToHom_op]
    exact Functor.map_isIso _ _
  have hinj : Function.Injective (L.presheaf.map a).hom :=
    (ConcreteCategory.bijective_of_isIso (L.presheaf.map a)).1
  change RingHom.ker (g₀.app U).hom =
    RingHom.ker ((L.presheaf.map a).hom.comp (g₀.app U).hom)
  exact (RingHom.ker_comp_of_injective _ hinj).symm

theorem actual_second_affine_own_mark_top_kernel
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (D : (physicalSecondReesBase R).Opens) (V : (Z t D).affineOpens) (a : Σ i, Marks i)
    (hmiss : ∀ b : Σ i, Marks i, b ≠ a →
      Disjoint (V.val : Set ↥(Z t D)) (Set.range (q t r M D b)))
    (hwhole : (⊤ : D.toScheme.Opens) ≤ (q t r M D a) ⁻¹ᵁ V.val) :
    J2 t r M D V = RingHom.ker (((q t r M D a).appLE V.val ⊤ hwhole).hom) :=
  (actual_second_affine_own_mark_kernel (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI)
    (avoid := avoid) (owns := owns) t r M h0 D V a hmiss).trans
    (full_mark_ker_appLE (q t r M D a) V.val hwhole)

theorem actual_second_affine_own_mark_spec_readback
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (D : (physicalSecondReesBase R).Opens) [IsAffine D.toScheme]
    (V : (Z t D).affineOpens) (a : Σ i, Marks i)
    (hwhole : (⊤ : D.toScheme.Opens) ≤ (q t r M D a) ⁻¹ᵁ V.val) :
    Spec.map ((q t r M D a).appLE V.val ⊤ hwhole) ≫ V.property.fromSpec =
      D.toScheme.isoSpec.inv ≫ q t r M D a := by
  have H := IsAffineOpen.SpecMap_appLE_fromSpec (q t r M D a) V.property
    (isAffineOpen_top D.toScheme) hwhole
  simpa only [IsAffineOpen.fromSpec_top] using H

end
end BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
