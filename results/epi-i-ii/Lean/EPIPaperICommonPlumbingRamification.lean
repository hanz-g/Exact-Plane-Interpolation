import EPIPaperICommonPlumbingUniformization
import EPIPaperICommonThicknessGenericPull

/-! I, §7.1. Multiplication of both indices by ramification preserves the marked normalization, its smooth chart and both power covers. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}

section
/-! I, §7.1. The power base change fixes the central fibre and its effect on the two stalk maps is literal substitution. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}

/-- The power base change, with the residue field map fixed. -/
abbrev powerBase (K : Type u) [Field K] {e : ℕ} (he : e ≠ 0) :
    Spec (.of (PowerSeries K)) ⟶ Spec (.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.expand e he (R:=K)).toRingHom)

theorem power_origin (he : e ≠ 0) :
    Completion.center K ≫ powerBase K he = Completion.center K := by
  rw [powerBase,Completion.center,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => ?_
  change PowerSeries.constantCoeff (PowerSeries.expand e he a) = PowerSeries.constantCoeff a
  simpa only [mul_zero,PowerSeries.coeff_zero_eq_constantCoeff] using
    PowerSeries.coeff_expand_mul e he a 0

theorem through_fibre (p : j ≫ w = i) (x : Z) (h : w (j x) = i x)
    (a : Y.presheaf.stalk (i x)) :
    j.stalkMap x (fromPoint w (j x) h a) = i.stalkMap x a := by
  subst i
  change (j.stalkMap x).hom _ = (j ≫ w).stalkMap x _
  rw [← at_self,at_comp,at_self]

theorem through_disk {y : Y} {z : R} (h : w z = y) (he : e ≠ 0)
    (p : w ≫ π = π' ≫ powerBase K he) (u : PowerSeries K) :
    fromPoint w z h (atBase π y u) = atBase π' z (PowerSeries.expand e he u) := by
  subst y
  rw [at_self]
  change w.stalkMap z (atBase π (w z) u) = _
  rw [atBase_comp,p,powerBase,atBase_map]
  rfl
end

section
/-! I, §7.1. Transport the completed local rings over a change of parameter without moving the given special branches. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsClosedImmersion j] {f g : Spec (.of (PowerSeries K)) ⟶ Z}
    {t : Completion.PairedAt x f g}

def transport (p : j ≫ w = i) (x : Z) :
    formalRing (Y.presheaf.stalk (i x)) →+* formalRing (R.presheaf.stalk (j x)) :=
  let a := fromPoint w (j x) (show w (j x) = i x from congrArg (fun a : Z ⟶ Y => a x) p)
  have : IsLocalHom a := at_local _
  onCompletion (map_maximalIdeal_le a)

theorem transport_special (p : j ≫ w = i) (s : formalRing (Y.presheaf.stalk (i x))) :
    specializeAt j t (transport p x s) = specializeAt i t s := by
  apply congrArg t.equiv
  exact square_completed (l:=(i.stalkMap x).hom) (j:=(j.stalkMap x).hom)
    (i.stalkMap_surjective x) (j.stalkMap_surjective x) _ (through_fibre p x _) s

omit [IsClosedImmersion i] [IsClosedImmersion j] in
theorem transport_base (p : j ≫ w = i) (he : e ≠ 0)
    (b₀ : w ≫ π = π' ≫ powerBase K he) (x : Z) (v : PowerSeries K) :
    transport p x (localBase π (i x) v) =
      localBase π' (j x) (PowerSeries.expand e he v) :=
  square_base (d:=(PowerSeries.expand e he).toRingHom)
    (r:=atBase π (i x)) (s:=atBase π' (j x)) _ (through_disk _ he b₀) v
end

section
/-! I, §7.1. The prescribed two generators pull back to a lift at the same node and the exponent is multiplied by the ramification index. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsClosedImmersion j] {f g : Spec (.of (PowerSeries K)) ⟶ Z}
    {t : Completion.PairedAt x f g}

def Lift.change (d : Lift i π t) (p : j ≫ w = i) (he : e ≠ 0)
    (b₀ : w ≫ π = π' ≫ powerBase K he) : Lift j π' t where
  u := transport p x d.u
  v := transport p x d.v
  c := PowerSeries.expand e he d.c
  left := (transport_special p d.u).trans d.left
  right := (transport_special p d.v).trans d.right
  vanishes := by
    obtain ⟨a,ha⟩ := d.vanishes
    rw [ha,map_mul,PowerSeries.expand_X]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ he) _
  product := by rw [← map_mul,d.product,transport_base p he b₀]

theorem Lift.new_order (d : Lift i π t) (p : j ≫ w = i) (he : e ≠ 0)
    (b₀ : w ≫ π = π' ≫ powerBase K he) {m : ℕ}
    (h : ∃ a, IsUnit a ∧ d.c = PowerSeries.X^m * a) :
    ∃ a, IsUnit a ∧ (d.change p he b₀).c = PowerSeries.X^(m*e) * a :=
  thicker he h
end

section
/-! I, §7.1. The marked special fibre, its smooth neighborhood and its scheme-theoretic mark survive ramification. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y} {he : e ≠ 0}

theorem fixed_fibre (x : IsPullback w π' π (powerBase K he))
    (a : IsPullback i b π (Completion.center K)) :
    ∃ j : Z ⟶ R, j ≫ w = i ∧ IsPullback j b π' (Completion.center K) := by
  have t : IsPullback i b π (Completion.center K ≫ powerBase K he) := by
    rw [power_origin]; exact a
  exact ⟨_,x.lift_fst _ _ _,IsPullback.of_right' t x⟩

theorem fixed_mark [IsSeparated π] (x : IsPullback w π' π (powerBase K he))
    (a : σ ≫ π = 𝟙 _) (p : j ≫ w = i)
    {U : Y.Opens} (inU : ⊤ ≤ σ ⁻¹ᵁ U) [SmoothOfRelativeDimension 1 (U.ι ≫ π)] :
    ∃ τ : Spec (.of (PowerSeries K)) ⟶ R,
      τ ≫ π' = 𝟙 _ ∧ τ ≫ w = powerBase K he ≫ σ ∧ τ.ker = σ.ker.comap w ∧
      τ.ker.comap j = σ.ker.comap i ∧ ⊤ ≤ τ ⁻¹ᵁ (w ⁻¹ᵁ U) ∧
      SmoothOfRelativeDimension 1 ((w ⁻¹ᵁ U).ι ≫ π') := by
  obtain ⟨τ,c,d,k⟩ := pullback_mark w x σ a
  refine ⟨τ,c,d,k,by rw [k,← comap_comp,p],?_,?_⟩
  · change ⊤ ≤ (τ ≫ w) ⁻¹ᵁ U
    rw [d]
    exact fun z _ => inU (x:=powerBase K he z) trivial
  exact MorphismProperty.of_isPullback ((isPullback_morphismRestrict w U).paste_vert x)
    inferInstance
end

section
/-! I, §7.1. Uniformize the transported coordinates on the original oriented arcs at the new index. -/
open Thickness (fromPoint at_self at_comp at_local)
variable {x : Z} {j : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
  {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsClosedImmersion j] {f g : Spec (.of (PowerSeries K)) ⟶ Z}
    {t : Completion.PairedAt x f g}
variable [IsLocallyNoetherian Z] [IsLocallyNoetherian R] [Flat π'] [CharZero K] [IsAlgClosed K]

/-- After power base change, the same two labelled arcs identify the
special chart with the power cover at the multiplied index. -/
theorem Lift.chart_after (d : Lift i π t)
    (a : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (l : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    {m : ℕ} (hm : m ≠ 0) (h : ∃ a, IsUnit a ∧ d.c = PowerSeries.X^m * a)
    (p : j ≫ w = i) (he : e ≠ 0) (b₀ : w ≫ π = π' ≫ powerBase K he)
    (s : IsPullback j b π' (Completion.center K)) :
    Nonempty (Uniformization (localBase π' (j x)) (specializeAt j t)
      (transport p x d.u) (transport p x d.v) (m*e)) :=
  (d.change p he b₀).uniformize a l s (mul_ne_zero hm he) (d.new_order p he b₀ h)
end

end
end EPI.FastChain.Plumbing
