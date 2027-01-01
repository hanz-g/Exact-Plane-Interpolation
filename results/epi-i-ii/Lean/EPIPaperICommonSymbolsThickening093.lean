import EPIPaperICommonFiniteArc
import EPIStableMarkedDisk
import EPI.GeneralTen

/-! Paper I, Lemma 3.1. Exact increments, quotient loss, actual very general sections and the
degree of the restored image. -/

namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

section
/-! The codimension inside the actual reduction image. -/
variable {i : Function.Injective v} {P : Submodule K Γ(strict v T,⊤)}
    {d₁ d₂ : ℕ} {e : Function.Injective (centres b)}

/-- Codimension in the image. The denominator of this quotient lives in
the reduction image itself, even when the restored space is larger. -/
theorem FiniteComparison.quotient_loss
    (h : FiniteComparison e i D T f s a c w P d₁ d₂) :
    finrank K (↥(imageAt e D w) ⧸
      (restored e i D T f s a c P).submoduleOf (imageAt e D w)) ≤ d₁ + d₂ := by
  let U := imageAt e D w
  let L := restored e i D T f s a c P
  let : Module.Finite K Γ(strict (centres b) D,⊤) :=
    Module.Finite.equiv (planeEquiv e D).symm
  have add := (L.submoduleOf U).finrank_quotient_add_finrank
  rw [(L.submoduleOfEquivInf U).finrank_eq] at add
  apply Nat.le_of_add_le_add_right (b := finrank K ↥(U ⊓ L))
  rw [add, Nat.add_comm]
  exact h.codim
end

section
/-! Include the empty thickening in the increment formula. -/
/-- Number of sections modulo t^r, including the empty thickening. -/
def thickDim (D : Div) (b : Ten → PowerSeries K × PowerSeries K) : ℕ → ℕ
  | 0 => 0
  | w+1 => levelDim D b w

theorem residue_zero_injective (D : Div) :
    Function.Injective (residueRows K D 0) := by
  have inj : Function.Injective (polynomialForm D K) := by
    intro r s a
    exact (pack_unpack r).symm.trans ((congrArg (pack _) a).trans (pack_unpack s))
  intro x y z
  change polynomialForm D K (fun i => x i 0) = polynomialForm D K (fun i => y i 0) at z
  funext i j
  have h : j = 0 := Fin.ext (by omega)
  rw [h]
  exact congrFun (inj z) i

theorem residue_faithful (D : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    finrank K (residues D b 0) = finrank K (jetSpace D b 0) :=
  (Submodule.equivMapOfInjective (residueRows K D 0)
    (residue_zero_injective D) (jetSpace D b 0)).finrank_eq.symm

/-- The adjacent-layer formula has no exceptional first term. -/
theorem thick_increment (D : Div) (r : ℕ) :
    finrank K (imageAt e D r) + thickDim D b r = thickDim D b (r+1) := by
  cases r with
  | zero =>
    rw [thickDim,thickDim,levelDim,add_zero,image_rank,residue_faithful,
      (sectionsEquiv e D 0).finrank_eq]
  | succ n =>
    rw [thickDim,thickDim,levelDim,levelDim]
    exact adjacent e D n
end

section
/-! Use sections on the actual very general surface in the lower bound and lifting criterion. -/
variable {L : Type*} [Field L] {u₀ : Ten → L × L}

/-- This identifies the left end of the paper's inequality on a single
very general marking, independently of the field of the central model. -/
theorem very_general_dimension (g : EPI.Ten.VeryGeneral u₀) (D : Div) :
    finrank L Γ(strict u₀ D,⊤) = genericDim (ordersOf D) (D.1.toNat+1) := by
  rw [(planeEquiv g.inj D).finrank_eq,Coble.sections,EPI.PolynomialJet.system_dimension,
    g.minimum]

theorem comparison_on_X (g : EPI.Ten.VeryGeneral u₀) (D : Div) (r : ℕ) :
    finrank L Γ(strict u₀ D,⊤) ≤ finrank K (imageAt e D r) ∧
    (finrank K (imageAt e D r) ≤ finrank L Γ(strict u₀ D,⊤) →
      Whole e D r ∧ ∀ k : ℕ, finrank K (Global D b (r+k)) =
        finrank K (Global D b r) + k * finrank L Γ(strict u₀ D,⊤)) := by
  rw [very_general_dimension g]
  exact ⟨(bounds e D r).1,fun h => ⟨(minimum e h).1,(minimum e h).2.2⟩⟩
end

section
/-! Identify the entire residual space with its image on the central surface. -/
variable (i : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)
include X Y

/-- Multiplication by the two defining equations lands in the original
section space on the special fibre. No generic rank hypothesis is used. -/
theorem product_lands (z : centres b = v) (d : 0 ≤ T.1)
    (u : T = TwoWeights.remainder D a c) (P : Submodule K Γ(strict v T,⊤)) :
    P.map (restore i T f s a c) ≤ LinearMap.range (plane e D) := by
  have h := (X.power a).mul (Y.power c)
  rintro _ ⟨t,_,rfl⟩
  have l : restore i T f s a c t ∈ sections (centres b) D := by
    rw [z]
    have j := sections_mul h.effective.1 d h.mem (planeEquiv i T t).property
    have eq : (a • fast + c • slow) + T = D := by
      rw [u,TwoWeights.remainder,add_comm,sub_add_cancel]
    rw [eq] at j
    exact j
  let r := (⟨_,l⟩ : sections (centres b) D)
  exact ⟨(planeEquiv e D).symm r,congrArg Subtype.val ((planeEquiv e D).apply_symm_apply r)⟩

theorem product_identifies (z : centres b = v) (d : 0 ≤ T.1)
    (u : T = TwoWeights.remainder D a c) (P : Submodule K Γ(strict v T,⊤)) :
    (restored e i D T f s a c P).map (plane e D) = P.map (restore i T f s a c) ∧
    finrank K (restored e i D T f s a c P) = finrank K P := by
  have g : Function.Injective (plane e D) :=
    (sections (centres b) D).subtype_injective.comp (planeEquiv e D).injective
  have m := Submodule.map_comap_eq_of_le (product_lands e i X Y z d u P)
  refine ⟨m,?_⟩
  rw [(Submodule.equivMapOfInjective (plane e D) g _).finrank_eq,restored,m]
  exact (Submodule.equivMapOfInjective _ (restore_inj i T X.nz Y.nz a c) P).finrank_eq.symm
end

section
/-! Multiplication removes every spurious constant when the residual degree is negative. -/
variable (i : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)

/-- In polynomial coordinates a negative degree has no sections.
In particular, degree zero and a negative degree must be distinguished. -/
def withDegree (P : Submodule K Γ(strict v T,⊤)) :=
  if 0 ≤ T.1 then P else ⊥

theorem withDegree_eq (d : 0 ≤ T.1) (P : Submodule K Γ(strict v T,⊤)) :
    withDegree P = P := ite_eq_left d

include X Y in
theorem agrees_after_restoring (z : centres b = v) (h : 0 ≤ D.1)
    (u : T = TwoWeights.remainder D a c) (P : Submodule K Γ(strict v T,⊤)) :
    (restored e i D T f s a c P).map (plane e D) = (withDegree P).map (restore i T f s a c) := by
  by_cases d : 0 ≤ T.1
  · rw [withDegree_eq d]
    exact (product_identifies e i X Y z d u P).1
  rw [withDegree,ite_eq_right d,Submodule.map_bot,restored,Submodule.map_comap_eq]
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨r,hr⟩,⟨t,_,rfl⟩⟩
  have m : restore i T f s a c t ∈ sections (centres b) D :=
    hr ▸ (planeEquiv e D r).property
  let t' := (planeEquiv i T t).val
  change f^a * s^c * t' ∈ sections (centres b) D at m
  change f^a * s^c * t' = 0
  by_cases y : t' = 0
  · rw [y,mul_zero]
  have l := (mem_sections.mp m).1
  have g := (X.power a).mul (Y.power c)
  rw [MvPolynomial.totalDegree_mul_of_isDomain g.nz y] at l
  rw [u,TwoWeights.remainder,Prod.fst_sub,← g.degree] at d
  omega

include X Y in
theorem restore_withDegree (z : centres b = v) (h : 0 ≤ D.1)
    (u : T = TwoWeights.remainder D a c) (P : Submodule K Γ(strict v T,⊤)) :
    restored e i D T f s a c (withDegree P) = restored e i D T f s a c P := by
  have g : Function.Injective (plane e D) :=
    (sections (centres b) D).subtype_injective.comp (planeEquiv e D).injective
  change ((withDegree P).map (restore i T f s a c)).comap (plane e D) = _
  rw [← agrees_after_restoring e i X Y z h u P,
    Submodule.comap_map_eq_of_injective g]
end

end
end EPI.Incidence.Coble.TwoWeights.Disk
