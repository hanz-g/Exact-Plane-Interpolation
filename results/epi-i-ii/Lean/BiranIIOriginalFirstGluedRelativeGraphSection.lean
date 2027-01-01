import BiranIIOriginalFirstGluedGraphArrow

/-! The actual section on the base-changed glued first family. The scalar t
is held fixed, so all supplied marked graphs with this t land in the same
family. Closedness/separation and the actual original roster are separate. -/
namespace BiranII.OriginalFirstGluedRelativeGraphSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

open BiranII.OriginalFirstGluedGraphArrow
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

def originalGluedFirstToParameter : Zb ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  proj ≫ pullback.snd π (originalParameterProjection k)

variable [Algebra k R]

/-- The common original parameter, with no change to its residue field. -/
def originalGluedCommonParameter (t : R) :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k R) t))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Lf" => (originalFirstGluedGraphArrow (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_glued_graph_parameter
    (i : ι) (g₀ : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g₀ = Ideal.span ({g₀ Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g₀ Polynomial.X)) (t : R) (ht : g₀ Polynomial.X = t)
    (hk : ∀ r : k, g₀ (Polynomial.C (algebraMap k (A i) r)) = algebraMap k R r) :
    Lf i g₀ hx hJ hreg ≫ Pu = mu t := by
  let X : Scheme.{u} := Xb
  let Z : Scheme.{u} := Zb
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let K : Scheme.{u} := Spec (CommRingCat.of (Polynomial k))
  let B : Scheme.{u} := Spec (CommRingCat.of (Polynomial (A i)))
  let pr : X ⟶ K := pullback.snd π (originalParameterProjection k)
  let pz : Z ⟶ X := proj
  let j : B ⟶ X := jb i
  let e : S ⟶ B := Spec.map (CommRingCat.ofHom g₀)
  let a := Polynomial.mapRingHom (algebraMap k (A i))
  let f : S ⟶ Z := Lf i g₀ hx hJ hreg
  have hf : f ≫ pz = e ≫ j :=
    actual_original_first_glued_graph_arrow_blowdown (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g₀ hx hJ hreg
  have hj : j ≫ pr = Spec.map (CommRingCat.ofHom a) := by
    dsimp only [j, pr, a, originalSurfaceAffineParameterMap]
    exact pullback.lift_snd _ _ _
  have hring : g₀.comp a = Polynomial.eval₂RingHom (algebraMap k R) t := by
    apply Polynomial.ringHom_ext
    · intro r
      change g₀ ((Polynomial.C r).map (algebraMap k (A i))) =
        Polynomial.eval₂ (algebraMap k R) t (Polynomial.C r)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      exact hk r
    · change g₀ ((Polynomial.X : Polynomial k).map (algebraMap k (A i))) =
        Polynomial.eval₂ (algebraMap k R) t Polynomial.X
      rw [Polynomial.map_X, Polynomial.eval₂_X]
      exact ht
  have he : e ≫ Spec.map (CommRingCat.ofHom a) = mu t := by
    change Spec.map (CommRingCat.ofHom g₀) ≫ Spec.map (CommRingCat.ofHom a) = mu t
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hring]
    rfl
  change f ≫ pz ≫ pr = mu t
  exact (Category.assoc f pz pr).symm.trans
    ((congrArg (fun l : S ⟶ X => l ≫ pr) hf).trans
      ((Category.assoc e j pr).trans
        ((congrArg (fun l : B ⟶ K => e ≫ l) hj).trans he)))

abbrev originalGluedRelativeFirstFamily (t : R) : Scheme.{u} :=
  pullback Pu (mu t)

def originalGluedRelativeGraphSection
    (i : ι) (g₀ : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g₀ = Ideal.span ({g₀ Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g₀ Polynomial.X)) (t : R) (ht : g₀ Polynomial.X = t)
    (hk : ∀ r : k, g₀ (Polynomial.C (algebraMap k (A i) r)) = algebraMap k R r) :
    Spec (CommRingCat.of R) ⟶ originalGluedRelativeFirstFamily (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t :=
  pullback.lift (Lf i g₀ hx hJ hreg) (𝟙 _)
    ((actual_original_glued_graph_parameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g₀ hx hJ hreg t ht hk).trans
      (Category.id_comp _).symm)

theorem actual_original_relative_graph_projections
    (i : ι) (g₀ : Polynomial (A i) →+* R) (hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i)
    (hJ : (Jb i).map g₀ = Ideal.span ({g₀ Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g₀ Polynomial.X)) (t : R) (ht : g₀ Polynomial.X = t)
    (hk : ∀ r : k, g₀ (Polynomial.C (algebraMap k (A i) r)) = algebraMap k R r) :
    originalGluedRelativeGraphSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g₀ hx hJ hreg t ht hk ≫
      pullback.fst Pu (mu t) = Lf i g₀ hx hJ hreg ∧
    originalGluedRelativeGraphSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i g₀ hx hJ hreg t ht hk ≫
      pullback.snd Pu (mu t) = 𝟙 (Spec (CommRingCat.of R)) :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

end
end BiranII.OriginalFirstGluedRelativeGraphSection
