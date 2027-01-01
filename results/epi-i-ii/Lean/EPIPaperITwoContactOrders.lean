import EPIPaperISimultaneousMarkedArcs

/-! Exact orders of the two determinantal ideals, with prescribed first
nonzero classes in the two *original* Hasse cokernels on the same arc. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet Module
open Image Bridge EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open PowerSeries
variable {K : Type*} [Field K] {v : Ten → K × K} {f p : R K}
variable {H : Germ.Chart} {k : Ten × Fin 2} {S : Columns K}
variable {y : Axes (PowerSeries K)} {W : Variables → PowerSeries K}

variable {a : Div} {d n : ℕ} {u : Fin d → K}

def powerDirection (n : ℕ) (u : Fin d → K) : Fin d → PowerSeries K :=
  (X : PowerSeries K)^n • (C ∘ u)

theorem powerDirection_small (hn : 0 < n) (u : Fin d → K) :
    constantCoeff ∘ powerDirection n u = 0 := by
  funext i
  change constantCoeff (((X : PowerSeries K)^n) * C (u i)) = 0
  rw [map_mul,map_pow,constantCoeff_X,zero_pow hn.ne',zero_mul]

theorem powerDirection_span (n : ℕ) (hu : u ≠ 0) :
    Ideal.span (Set.range (powerDirection n u)) = Ideal.span {(X : PowerSeries K)^n} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨C (u i),rfl⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    have h : powerDirection n u i ∈ Ideal.span (Set.range (powerDirection n u)) :=
      Ideal.subset_span ⟨i,rfl⟩
    have g := Ideal.mul_mem_right (C ((u i)⁻¹)) _ h
    change (X : PowerSeries K)^n * C (u i) * C ((u i)⁻¹) ∈ _ at g
    rwa [mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,mul_one] at g

def leadingClass (v : Ten → K × K) (a : Div) (n : ℕ)
    (b : Ten → PowerSeries K × PowerSeries K) (z : CoeffCol a → PowerSeries K) : Coker v a :=
  (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ (coeff n ∘ jetRows a b z)

theorem Resolved.leading {z : CoeffCol a → PowerSeries K} {b : Ten → PowerSeries K × PowerSeries K}
    {M : Complement K a d} {i : CoeffCol a} {c : PowerSeries K}
    (r : Resolved b i (M.map C) c z (powerDirection n u)) :
    leadingClass v a n b z = classes v M u := by
  change (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ (coeff n ∘ jetRows a b z) =
    (LinearMap.range (Normal.matrix v a).mulVecLin).mkQ (M *ᵥ u)
  rw [r.2,powerDirection,mulVec_smul,← mulVec_map]
  apply congrArg
  funext j
  change coeff n ((X : PowerSeries K)^n * C ((M *ᵥ u) j)) = (M *ᵥ u) j
  rw [coeff_mul_C,coeff_X_pow]
  simp

open scoped Classical in
def contactIdeal (K : Type*) [Field K] {V : Type*} [Zero V] (n : ℕ) (F : V) :
    Ideal (PowerSeries K) :=
  if F = 0 then ⊥ else Ideal.span {(X : PowerSeries K)^n}

theorem directionIdeal {V : Type*} [AddCommGroup V] [Module K V] (n : ℕ)
    (M : (Fin d → K) →ₗ[K] V) (h : Function.Injective M) (z : Fin d → K) :
    Ideal.span (Set.range (powerDirection n z)) = contactIdeal K n (M z) := by
  unfold contactIdeal
  split
  next e =>
    have a : z = 0 := h (e.trans (map_zero M).symm)
    refine le_bot_iff.mp (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    change (X : PowerSeries K)^n * C (z i) = 0
    rw [a,Pi.zero_apply,map_zero,mul_zero]
  next e =>
    exact powerDirection_span n fun b => e (by rw [b,map_zero])

def ContactOrders (v : Ten → K × K) (f p : R K) (H : Germ.Chart)
    (k : Ten × Fin 2) (S : Columns K) (r s : ℕ) (F : Coker v fast) (G : Coker v slow)
    (W : Variables → PowerSeries K) : Prop :=
  (∃ u w, FormalLift v f p H k S ⟨powerDirection r u,powerDirection s w,0⟩ W ∧
    classes v S.left u = F ∧ classes v S.right w = G) ∧
  Based v H constantCoeff C (marksOf W) ∧
  (universalJump fast).map (evaluateFamily (marksOf W)) = contactIdeal K r F ∧
  (universalJump slow).map (evaluateFamily (marksOf W)) = contactIdeal K s G ∧
  leadingClass v fast r (marksOf W) (fstEq W) = F ∧
  leadingClass v slow s (marksOf W) (sndEq W) = G

theorem Adapted.two_orders (h : Adapted v f p H k S) {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (F : Coker v fast) (G : Coker v slow) :
    ∃! W, ContactOrders v f p H k S r s F G W := by
  obtain ⟨u,eu⟩ := h.left.basis.2 F
  obtain ⟨w,ew⟩ := h.right.basis.2 G
  let y : Axes (PowerSeries K) := ⟨powerDirection r u,powerDirection s w,0⟩
  have t : y.small constantCoeff :=
    ⟨powerDirection_small hr u,powerDirection_small hs w,map_zero _⟩
  obtain ⟨W,l,uniq⟩ := h.formal_lift t
  obtain ⟨lf,ls⟩ := l.ideals h
  refine ⟨W,⟨⟨u,w,l,eu,ew⟩,l.2.based,?_,?_,?_,?_⟩,?_⟩
  · rw [← eu]
    exact lf.trans (directionIdeal r _ h.left.basis.1 u)
  · rw [← ew]
    exact ls.trans (directionIdeal s _ h.right.basis.1 w)
  · exact (l.2.left.leading (v := v) (n:=r) (u:=u)).trans eu
  · exact (l.2.right.leading (v := v) (n:=s) (u:=w)).trans ew
  rintro W' ⟨⟨u',w',l',eu',ew'⟩,_⟩
  have a := h.left.basis.1 (eu'.trans eu.symm)
  have b := h.right.basis.1 (ew'.trans ew.symm)
  subst u' w'
  exact uniq W' l'

end
end EPI.Incidence.Coble.MarkedSlice
