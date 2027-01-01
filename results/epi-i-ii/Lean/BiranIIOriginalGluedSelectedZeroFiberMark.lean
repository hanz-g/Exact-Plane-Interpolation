import BiranIIOriginalFirstTypedMarkedRelativeGraphComparison
import BiranIIOriginalFirstRelativeSelectedRatioDiscrimination
import BiranIIOriginalPointedCoordinateGraph

/-! The actual glued first zero fiber: the selected section point lands in it, is closed, and
same-chart selected images are disjoint when their actual ratio values differ. The typed and
Rees constructions select the same point. No reindexing of the physical common base is required. -/
namespace BiranII.OriginalGluedSelectedZeroFiberMark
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "zPar" => (parameterZero (k := k))
local notation "Zzero" => (pullback Pu zPar)

open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison
local notation "label" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "apar" i:arg => (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))))

def originalGluedZeroFiberToRelative (t : R) (r : R →+* k)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    Zzero ⟶ pullback Pu (mu t) := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let C : Scheme.{u} := Zzero
  let B : Scheme.{u} := Zb
  let rp : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let e : C ⟶ B := pullback.fst Pu zPar
  let d : C ⟶ K := pullback.snd Pu zPar
  have h : e ≫ Pu = d ≫ zPar := pullback.condition
  exact pullback.lift e (d ≫ rp) (h.trans
    ((congrArg (d ≫ ·) h0.symm).trans (Category.assoc d rp (mu t)).symm))

def originalGluedRelativeSelectedZeroFiberMark (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    Spec (CommRingCat.of k) ⟶ Zzero := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let E : Scheme.{u} := pullback Pu (mu t)
  let m : S ⟶ E := sec i g hx hJ hreg t ht hk
  let a : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let b : E ⟶ Zb := pullback.fst Pu (mu t)
  let d : E ⟶ S := pullback.snd Pu (mu t)
  have hdm : m ≫ d = 𝟙 S :=
    (actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g hx hJ hreg t ht hk).2
  have hP : b ≫ Pu = d ≫ mu t := pullback.condition
  refine pullback.lift ((a ≫ m) ≫ b) (𝟙 K) ?_
  exact (Category.assoc (a ≫ m) b Pu).trans
    ((congrArg ((a ≫ m) ≫ ·) hP).trans
      ((Category.assoc (a ≫ m) d (mu t)).symm.trans
        ((congrArg (· ≫ mu t) ((Category.assoc a m d).trans
          ((congrArg (a ≫ ·) hdm).trans (Category.comp_id a)))).trans
          (h0.trans (Category.id_comp zPar).symm))))

theorem actual_original_glued_selected_zero_fiber_mark_agrees (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0) ≫ (originalGluedZeroFiberToRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r h0) =
      Spec.map (CommRingCat.ofHom r) ≫ sec i g hx hJ hreg t ht hk := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let E : Scheme.{u} := pullback Pu (mu t)
  let C : Scheme.{u} := Zzero
  let B : Scheme.{u} := Zb
  let rp : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let m : S ⟶ E := sec i g hx hJ hreg t ht hk
  let s : K ⟶ C := originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0
  let e : C ⟶ E := originalGluedZeroFiberToRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r h0
  let a : E ⟶ B := pullback.fst Pu (mu t)
  let b : E ⟶ S := pullback.snd Pu (mu t)
  let x : C ⟶ B := pullback.fst Pu zPar
  let y : C ⟶ K := pullback.snd Pu zPar
  have hea : e ≫ a = x := pullback.lift_fst _ _ _
  have heb : e ≫ b = y ≫ rp := pullback.lift_snd _ _ _
  have hsx : s ≫ x = (rp ≫ m) ≫ a := pullback.lift_fst _ _ _
  have hsy : s ≫ y = 𝟙 K := pullback.lift_snd _ _ _
  have hmb : m ≫ b = 𝟙 S :=
    (actual_original_relative_graph_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk).2
  change s ≫ e = rp ≫ m
  apply pullback.hom_ext
  · exact (Category.assoc s e a).trans ((congrArg (s ≫ ·) hea).trans hsx)
  · exact (Category.assoc s e b).trans ((congrArg (s ≫ ·) heb).trans
      ((Category.assoc s y rp).symm.trans
        ((congrArg (· ≫ rp) hsy).trans ((Category.id_comp rp).trans
          ((Category.assoc rp m b).trans
            ((congrArg (rp ≫ ·) hmb).trans (Category.comp_id rp))).symm))))

theorem actual_original_selected_zero_fiber_mark_section (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0) ≫ pullback.snd Pu zPar =
      𝟙 (Spec (CommRingCat.of k)) :=
  pullback.lift_snd _ _ _

theorem actual_original_selected_zero_fiber_mark_closed [IsSeparated π] (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    IsClosedImmersion (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0) := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let C : Scheme.{u} := Zzero
  let q : K ⟶ C := originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0
  let b : C ⟶ K := pullback.snd Pu zPar
  let _ : IsSeparated Pu := actual_original_glued_first_to_parameter_separated (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsSeparated b := IsSeparated.instSndScheme Pu zPar
  have h : q ≫ b = 𝟙 K := actual_original_selected_zero_fiber_mark_section (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0
  let _ : IsClosedImmersion (q ≫ b) := by
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp q b

theorem actual_original_selected_zero_fiber_same_chart_disjoint (i : ι) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (g₀ g₁ : Polynomial (A i) →+* R)
    (hJ₀ : (Jb i).map g₀ = Ideal.span ({g₀ Polynomial.X} : Set R))
    (hJ₁ : (Jb i).map g₁ = Ideal.span ({g₁ Polynomial.X} : Set R))
    (hreg₀ : IsLeftRegular (g₀ Polynomial.X)) (hreg₁ : IsLeftRegular (g₁ Polynomial.X))
    (t : R) (ht₀ : g₀ Polynomial.X = t) (ht₁ : g₁ Polynomial.X = t)
    (hk₀ : ∀ a : k, g₀ (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (hk₁ : ∀ a : k, g₁ (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k)
    (hC₀ : RingHom.comp r (RingHom.comp g₀ Polynomial.C) = (label i).toRingHom)
    (hC₁ : RingHom.comp r (RingHom.comp g₁ Polynomial.C) = (label i).toRingHom)
    (b : Polynomial (A i)) (hb : b ∈ Jb i)
    (q₀ q₁ : R) (hq₀ : g₀ b = g₀ Polynomial.X * q₀) (hq₁ : g₁ b = g₁ Polynomial.X * q₁)
    (hne : r q₀ ≠ r q₁)
    (hzero : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    Disjoint (Set.range (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g₀ hx hJ₀ hreg₀ t ht₀ hk₀ r hzero))
      (Set.range (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g₁ hx hJ₁ hreg₁ t ht₁ hk₁ r hzero)) := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let E : Scheme.{u} := pullback Pu (mu t)
  let C : Scheme.{u} := Zzero
  let a : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let m₀ : S ⟶ E := sec i g₀ hx hJ₀ hreg₀ t ht₀ hk₀
  let m₁ : S ⟶ E := sec i g₁ hx hJ₁ hreg₁ t ht₁ hk₁
  let inc : C ⟶ E := originalGluedZeroFiberToRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r hzero
  let Q₀ : K ⟶ C := originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g₀ hx hJ₀ hreg₀ t ht₀ hk₀ r hzero
  let Q₁ : K ⟶ C := originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i g₁ hx hJ₁ hreg₁ t ht₁ hk₁ r hzero
  let z : ↥K := (⊥ : PrimeSpectrum k)
  have H₀ : Q₀ ≫ inc = a ≫ m₀ :=
    actual_original_glued_selected_zero_fiber_mark_agrees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g₀ hx hJ₀ hreg₀ t ht₀ hk₀ r hzero
  have H₁ : Q₁ ≫ inc = a ≫ m₁ :=
    actual_original_glued_selected_zero_fiber_mark_agrees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g₁ hx hJ₁ hreg₁ t ht₁ hk₁ r hzero
  have e₀ : inc (Q₀ z) = m₀ (a z) := (Scheme.Hom.comp_apply Q₀ inc z).symm.trans
    ((congrArg (fun h : K ⟶ E => h z) H₀).trans (Scheme.Hom.comp_apply a m₀ z))
  have e₁ : inc (Q₁ z) = m₁ (a z) := (Scheme.Hom.comp_apply Q₁ inc z).symm.trans
    ((congrArg (fun h : K ⟶ E => h z) H₁).trans (Scheme.Hom.comp_apply a m₁ z))
  have hnm : m₀ (a z) ≠ m₁ (a z) :=
    actual_original_relative_same_chart_selected_points_ne (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i hx g₀ g₁ hJ₀ hJ₁ hreg₀ hreg₁ t ht₀ ht₁ hk₀ hk₁ r hC₀ hC₁ b hb q₀ q₁ hq₀ hq₁ hne
  have hnQ : Q₀ z ≠ Q₁ z := fun h =>
    hnm (e₀.symm.trans ((congrArg (fun x : ↥C => inc x) h).trans e₁))
  let _ : Subsingleton ↥K := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  change Disjoint (Set.range Q₀) (Set.range Q₁)
  refine Set.disjoint_left.mpr ?_
  intro x h₀ h₁
  obtain ⟨y₀, hy₀⟩ := h₀
  obtain ⟨y₁, hy₁⟩ := h₁
  have ea₀ : y₀ = z := Subsingleton.elim _ _
  have ea₁ : y₁ = z := Subsingleton.elim _ _
  exact hnQ ((congrArg (fun y : ↥K => Q₀ y) ea₀).symm.trans
    (hy₀.trans (hy₁.symm.trans (congrArg (fun y : ↥K => Q₁ y) ea₁))))

theorem actual_original_glued_selected_zero_fiber_mark_agrees_typed (i : ι) (g : Polynomial (A i) →+* R)
    (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (t : R) (ht : g Polynomial.X = t)
    (hk : ∀ a : k, g (Polynomial.C (algebraMap k (A i) a)) = algebraMap k R a)
    (r : R →+* k) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar)
    (hwhole : Spec.map (CommRingCat.ofHom g) ≫ apar i = mu t) :
    (originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0) ≫
        (originalGluedZeroFiberToRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r h0) =
      Spec.map (CommRingCat.ofHom r) ≫
        originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          i (originalFirstGraphTauArrow (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg)
          (Spec.map (CommRingCat.ofHom g)) (mu t)
          (actual_original_first_graph_tau_arrow_projection (v := v i) (π := π) (hv := hv i) (I := I) g hx hJ hreg) hwhole :=
  (actual_original_glued_selected_zero_fiber_mark_agrees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk r h0).trans
    (congrArg ((Spec.map (CommRingCat.ofHom r)) ≫ ·)
      (actual_original_first_typed_marked_relative_section_eq_original_graph (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g hx hJ hreg t ht hk hwhole).symm)

end
end BiranII.OriginalGluedSelectedZeroFiberMark
