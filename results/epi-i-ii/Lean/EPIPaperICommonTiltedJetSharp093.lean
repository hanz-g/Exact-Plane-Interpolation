import EPIPaperICommonTiltedJetBounds093
import EPIPaperICommonIndependentJetLemma093

/-! I, Lemma 8.1. A sharp intrinsic test gives equality on a dense open of the entire affine direction chart. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Module Filter

section
/-! Actual Artin quotient on any affine neighbourhood of the support. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet
open Lift (atOpen cut_before)
open Branch IsLocalRing Scheme.IdealSheafData

/-- Actual restriction from an affine neighbourhood to the finite
subscheme, with the base module structure on global functions. -/
theorem restriction (I : X.IdealSheafData) (h : IsAffineOpen U)
    (p : (I.support : Set X) ⊆ U) :
    let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
    let _ : Algebra K Γ(I.subscheme,⊤) := (baseRingToGlobalSections K I.subscheme).toAlgebra
    ∃ L : Γ(X,U) →ₗ[K] Γ(I.subscheme,⊤), Function.Surjective L ∧
      ∀ x, L x = 0 ↔ x ∈ I.ideal ⟨U,h⟩ := by
  let f := I.subschemeι
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨f ≫ (X ↘ Spec (.of K))⟩
  let _ : Algebra K Γ(I.subscheme,⊤) := (baseRingToGlobalSections K I.subscheme).toAlgebra
  have u : ⊤ ≤ f ⁻¹ᵁ U := fun x _ => p (I.range_subschemeι.subset ⟨x,rfl⟩)
  let g : Γ(X,U) →ₐ[K] Γ(I.subscheme,⊤) :=
    { toRingHom := atOpen f u
      commutes' := by
        intro y
        change atOpen f u (baseMap U.leTop (baseRingToGlobalSections K X y)) =
          baseRingToGlobalSections K I.subscheme y
        rw [cut_before f u _ le_top]
        refine (ConcreteCategory.congr_hom f.appLE_eq_app _).trans ?_
        change f.appTop (baseRingToGlobalSections K X y) = _
        rw [baseRingToGlobalSections_apply,baseRingToGlobalSections_apply,
          ← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop]
        rfl }
  have w : ∀ (O : I.subscheme.Opens) (e : O = f ⁻¹ᵁ U),
      Function.Surjective (atOpen f e.le) ∧
        ∀ x, atOpen f e.le x = 0 ↔ x ∈ I.ideal ⟨U,h⟩ := by
    rintro _ rfl
    unfold atOpen
    rw [Scheme.Hom.appLE_eq_app]
    refine ⟨I.subschemeι.app_surjective U h,fun x => ?_⟩
    have k := I.subschemeι.ker_apply ⟨U,h⟩
    rw [I.ker_subschemeι] at k
    rw [k]
    exact Iff.rfl
  refine ⟨g.toLinearMap,?_⟩
  exact w ⊤ (top_unique u).symm
end TiltedJet
end

section
/-! All directions on the actual third infinitesimal neighbourhood, without a chosen uniformizer. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet
open Lift (atOpen cut_before)
open Branch IsLocalRing Scheme.IdealSheafData
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

/-- A coordinate system on the complete ratio space. Its fibres are
precisely congruence classes modulo the cube of the marked ideal. -/
structure Ratios (K : Type u) [Field K] {A : Type u} [CommRing A] [Algebra K A]
    (J : Ideal A) where
  coord : A →ₗ[K] (Fin 3 → K)
  onto : Function.Surjective coord
  zero : ∀ x, coord x = 0 ↔ x ∈ J^3

theorem chart (P : RationalSection K I) (h : IsAffineOpen U)
    (p : (I.support : Set X) ⊆ U) :
    Nonempty (Ratios K (I.ideal ⟨U,h⟩)) := by
  obtain ⟨q,hq,rfl⟩ := P
  let J := q.ker^3
  let f := X ↘ Spec (.of K)
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ f⟩
  let _ : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  let _ : Algebra K Γ(J.subscheme,⊤) := (baseRingToGlobalSections K J.subscheme).toAlgebra
  have len : J.IsEffectiveCartier ∧ IsFinite (J.subschemeι ≫ f) ∧
      Module.Finite K Γ(J.subscheme,⊤) ∧ finrank K Γ(J.subscheme,⊤) = 3 :=
    EPI.NativeSpatialMarkedCurveLength.actual_native_smooth_curve_rational_section_spatial_length
      K f q hq 3
  let _ := len.2.2.1
  let e := (Module.finBasisOfFinrankEq K Γ(J.subscheme,⊤) len.2.2.2).equivFun
  have p₃ : (J.support : Set X) ⊆ U := by
    intro x hx
    apply p
    unfold J at hx
    rwa [support_pow _ 3 (by decide)] at hx
  obtain ⟨v,t,u⟩ := restriction (K:=K) J h p₃
  refine ⟨e.toLinearMap.comp v,e.surjective.comp t,?_⟩
  intro x
  change e (v x) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective,u]
  exact (congrArg (fun Y : Ideal Γ(X,U) => x ∈ Y)
    (congrArg (fun Y => Y ⟨U,h⟩) (Scheme.IdealSheafData.ideal_pow q.ker 3))).to_iff
end TiltedJet
end

section
/-! A polynomial lift of the full ratio space. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet

/-- A linear splitting gives three polynomial coordinates on the chart.
No splitting enters the resulting subspace. -/
theorem Ratios.lift {A : Type u} [CommRing A] [Algebra K A]
    {J : Ideal A} (q : Ratios K J) :
    ∃ r : (Fin 3 → K) →ₗ[K] A, polynomial (fun t => r t) ∧
      ∀ t, q.coord (r t) = t := by
  obtain ⟨r,hr⟩ := q.coord.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr q.onto)
  refine ⟨r,?_,fun t => DFunLike.congr_fun hr t⟩
  let b := Pi.basisFun K (Fin 3)
  have d : (fun t => r t) = fun t : Fin 3 → K => ∑ i, t i • r (b i) := by
    funext t
    have a : ∑ i, t i • b i = t := by
      simpa only [b,Pi.basisFun_repr] using b.sum_repr t
    apply (congrArg r a.symm).trans
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => r.map_smul (t i) (b i))
  rw [d]
  refine polynomial.sum _ (fun i t => t i • r (b i)) (fun i =>
    polynomial.smul ?_ (polynomial.constant _))
  exact ⟨MvPolynomial.X i,fun t => MvPolynomial.eval_X _⟩
end TiltedJet
end

section
/-! Uniformity in the lift of the direction. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet
attribute [local instance 2100] AffineParameters.zariski

/-- Simultaneous bound for every lift of every point of a dense open
in the three-dimensional space. The original direction lies in this open. -/
theorem near [Infinite K] [Module.Finite K Γ(symPow V m ⊗ T,⊤)]
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    {J : Ideal Γ(X,U)} (q : Ratios K J) (d : Monotone w)
    (j : ∀ i, w (i+1) ≤ w i + 3) :
    ∃ Z : Set (Fin 3 → K), IsOpen Z ∧ 0 ∈ Z ∧ Dense Z ∧
      ∀ r, q.coord r ∈ Z → finrank K (space K h b l J w m r) ≤
        finrank K (space K h b l J w m 0) := by
  obtain ⟨t,pol,inv⟩ := q.lift
  have ev := upper (m:=m) h b l J w 0 pol
  rw [map_zero] at ev
  obtain ⟨Z,a,c,k,l₁⟩ := IndependentJet.dense_neighbourhood 0 _ ev
  refine ⟨Z,a,c,k,fun r g => ?_⟩
  have e : r - t (q.coord r) ∈ J^3 := by
    rw [← q.zero,map_sub,inv,sub_self]
  rw [same (K:=K) h b l d j m e]
  exact l₁ (q.coord r) g
end TiltedJet
end

section
/-! Comparison with the intrinsic subspace at zero. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet
attribute [local instance 2100] AffineParameters.zariski
variable {M L : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V}
  {p : V ⟶ M.obj} {z : i ≫ p = 0}

/-- At the reference direction the chart test is precisely the
intrinsic weighted subspace, with no loss from normalization. -/
theorem original (a : (ShortComplex.mk i p z).ShortExact)
    (B : Chart i p L.obj) (h : (I.support : Set X) ⊆ B.domain) (d : Monotone w) (m : ℕ) :
    space K B.affine B.pair B.twist (I.ideal ⟨B.domain,B.affine⟩) w m 0 =
      sections K i p I w m L.obj := by
  ext x
  rw [mem,zero]
  exact (one_chart a B.affine B.good B.twist I h d x).symm

/-- The same equality on a dense open in any coordinate system on
the full ratio space, with no dependence on a choice of lift. -/
def Exact (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (B : Chart i p L.obj) (I : X.IdealSheafData) (w : ℕ → ℕ) (m : ℕ) (N : ℤ) : Prop :=
  let J := I.ideal ⟨B.domain,B.affine⟩
  Nonempty (Ratios K J) ∧ ∀ q : Ratios K J,
    ∃ Z : Set (Fin 3 → K), IsOpen Z ∧ 0 ∈ Z ∧ Dense Z ∧
      ∀ r, q.coord r ∈ Z →
        (finrank K (space K B.affine B.pair B.twist J w m r) : ℤ) = N
end TiltedJet
end

section
/-! Sharpness after varying a direction on a fixed bundle. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet
attribute [local instance 2100] AffineParameters.zariski
variable {M L : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V}
  {p : V ⟶ M.obj} {z : i ≫ p = 0}
open Lift (atOpen cut_before)
open Branch IsLocalRing Scheme.IdealSheafData
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

/-- A sharp test at the extension direction implies sharpness on a
dense open in the space of independent directions on the same bundle. -/
theorem sharp [Infinite K] (a : (ShortComplex.mk i p z).ShortExact)
    (P : RationalSection K I) (B : Chart i p L.obj) (h : (I.support : Set X) ⊆ B.domain)
    (v : SimpleIdeal K (I.ideal ⟨B.domain,B.affine⟩)) (d : Monotone w)
    (j : ∀ i, w (i+1) ≤ w i + 3) {N : ℤ}
    (low : N + ((∑ i : Fin (m+1), w i : ℕ):ℤ) ≤
      (finrank K Γ(symPow V m ⊗ L.obj,⊤):ℤ))
    (high : (finrank K (sections K i p I w m L.obj):ℤ) ≤ N) :
    Exact K B I w m N := by
  have := finite_globals (K:=K) a L m
  refine ⟨chart P B.affine h,fun q => ?_⟩
  obtain ⟨Z,k,c,u,e⟩ := near (m:=m) B.affine B.pair B.twist q d j
  rw [original a B h d m] at e
  refine ⟨Z,k,c,u,fun r hr => ?_⟩
  have hi := Int.ofNat_le.mpr (e r hr)
  have lo := Int.ofNat_le.mpr (cost (m:=m) B.affine B.pair B.twist v w r)
  rw [Nat.cast_add] at lo
  exact le_antisymm (hi.trans high) (le_of_add_le_add_right (low.trans lo))
end TiltedJet
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
