import EPIPaperICommonSymmetricSaturatedSection

/-! Ordinary and arbitrary sublines give equivalent independent upper-bound tests -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)
variable {L : X.Modules} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open Hartogs Filter
attribute [local instance] openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open TauCeti.AlgebraicGeometry
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable (I : X.IdealSheafData)
open Module
attribute [local instance] Presented.split_qc Presented.pull_qc
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

section
/-! Producing the ordinary centre and both saturation facts from the geometric hypotheses -/
namespace Presented

theorem four_centre [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    ∃ U : LineExtension.Rows M, finrank K (markedKernel K (p.ker^3) U.p) = 4 := by
  obtain ⟨_,_,_,_,_,U,u⟩ := (general_test_point (M:=M) p hp d g).avoid ∅ (by simp)
  exact ⟨U,u.ranks.1⟩

theorem transfer_negative [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (e : B.obj ⊗ N.obj ≅ M.obj) (t : B.eulerDegree K ≤ -4)
    [R.E.IsQuasicoherent] {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    ∃ S : LineExtension.Rows M, weightedDim K M p.ker L w m S ≤ count K R p.ker w m L.obj := by
  let O : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  obtain ⟨U,u⟩ := four_centre (M:=M) K p hp g d
  exact from_negative (B:=B) (N:=N) (M:=M) K R p hp g d e t U u
    (saturated_twist (B:=O) (N:=M) U B.dual)
    (fun A => saturated_row (B:=B) (N:=N) A) k s L m
end Presented
end

section
/-! Any prescribed subline can be replaced by a sufficiently negative one with identical weighted spaces -/
namespace Presented

theorem smaller_line [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    (e : B.obj ⊗ N.obj ≅ M.obj) [R.E.IsQuasicoherent] :
    ∃ (C D : InvertibleSheaf X) (i : C.obj ⟶ R.E) (q : R.E ⟶ D.obj) (z : i ≫ q = 0),
      (ShortComplex.mk i q z).ShortExact ∧
      C.eulerDegree K ≤ -4 ∧ Nonempty (C.obj ⊗ D.obj ≅ M.obj) ∧
      ∀ {w : ℕ → ℕ}, Monotone w → (∀ a, w (a+1) ≤ w a + 3) →
        ∀ (m : ℕ) (L : InvertibleSheaf X),
        weighted i q p.ker w m L.obj = weighted R.i R.p p.ker w m L.obj := by
  let n := 5 + (-B.eulerDegree K).toNat + (-N.eulerDegree K).toNat
  obtain ⟨J,t⟩ := point_power_degree p hp n
  let C := J.toInvertibleSheaf
  have v : C.eulerDegree K = -(n : ℤ) := t
  obtain ⟨i,D,⟨q,z,a⟩,h⟩ := negative (B:=B) (N:=N) K R p hp g C 3 (by decide)
    (by unfold n at v;omega) (by unfold n at v;omega)
    (saturated_twist (B:=B) (N:=N) R C.dual)
  refine ⟨C,D,i,q,z,a,by unfold n at v;omega,⟨wedgeIso (L:=C) (N:=D) a ≪≫
    (wedgeIso (L:=B) (N:=N) R.short).symm ≪≫ e⟩,?_⟩
  intro w k s m L
  exact weighted_by_direction (D:=C) (M:=D) (D':=B) (M':=N) (d:=3)
    (K:=K) (I:=p.ker) ⟨p,hp,rfl⟩ L a R.short h k s m
end Presented
end

section
/-! Each independent example with an arbitrary line subbundle transfers to the ordinary locus -/
namespace Presented

theorem transfer_row [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (e : B.obj ⊗ N.obj ≅ M.obj)
    [R.E.IsQuasicoherent] {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    ∃ S : LineExtension.Rows M, weightedDim K M p.ker L w m S ≤ count K R p.ker w m L.obj := by
  obtain ⟨C,D,i,q,z,a,t,⟨u⟩,h⟩ := smaller_line (B:=B) (N:=N) (M:=M) K R p hp g e
  let P : EPI.ExtRow C.obj D.obj := ⟨R.E,i,q,z,a⟩
  let _ : P.E.IsQuasicoherent := inferInstanceAs R.E.IsQuasicoherent
  obtain ⟨S,b⟩ := transfer_negative (B:=C) (N:=D) (M:=M) K P p hp g d u t k s L m
  have y : actualSaturatedWeightedSections (K:=K) i q p.ker w m L.obj =
      actualSaturatedWeightedSections (K:=K) R.i R.p p.ker w m L.obj := by
    ext x
    change x ∈ weighted i q p.ker w m L.obj ↔ x ∈ weighted R.i R.p p.ker w m L.obj
    rw [h k s m L]
  change _ ≤ finrank K (actualSaturatedWeightedSections (K:=K) i q p.ker w m L.obj) at b
  rw [y] at b
  exact ⟨S,b⟩
end Presented
end

section
/-! Upper bounds witnessed by any independent extension of lines -/
namespace Presented

omit [IsIntegral X] in
theorem line_row_qc (B N : InvertibleSheaf X) (R : EPI.ExtRow B.obj N.obj) :
    R.E.IsQuasicoherent :=
  (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact R.short inferInstance inferInstance

def anyBound (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (J : X.IdealSheafData) (w : ℕ → ℕ) (m : ℕ)
    (L : InvertibleSheaf X) (r : ℕ) : Prop :=
  ∃ (B N : InvertibleSheaf X) (R : EPI.ExtRow B.obj N.obj), Nonempty (B.obj ⊗ N.obj ≅ M.obj) ∧
    let _ := line_row_qc B N R
    count K R J w m L.obj ≤ r

theorem anyBound.ordinary [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    {L : InvertibleSheaf X} {m r : ℕ} (b : anyBound K M p.ker w m L r) :
    ∃ S : LineExtension.Rows M, weightedDim K M p.ker L w m S ≤ r := by
  obtain ⟨B,N,R,⟨e⟩,u⟩ := b
  let _ := line_row_qc B N R
  obtain ⟨S,v⟩ := transfer_row (B:=B) (N:=N) (M:=M) K R p hp g d e k s L m
  exact ⟨S,v.trans u⟩
end Presented
end

section
/-! Replacing the two examples by ordinary ones preserves every upper-bound test -/
namespace Presented

theorem anyBound.iff [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m r : ℕ) :
    anyBound K M p.ker w m L r ↔
      ∃ S : LineExtension.Rows M, weightedDim K M p.ker L w m S ≤ r := by
  refine ⟨anyBound.ordinary (M:=M) K p hp g d k s,?_⟩
  rintro ⟨S,h⟩
  let O : InvertibleSheaf X := ⟨𝟙_ X.Modules,inferInstance⟩
  exact ⟨O,M,S,⟨λ_ M.obj⟩,h⟩

attribute [local instance] row_quasi

theorem anyBound.zero [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m : ℕ) :
    anyBound K M p.ker w m L 0 ↔
      ∃ S : LineExtension.Rows M, weighted S.i S.p p.ker w m L.obj = ⊥ := by
  rw [anyBound.iff K p hp g d k s]
  apply exists_congr
  intro S
  rw [← weighted_zero K _ _ _ _ S]
  omega
end Presented
end

section
/-! A pole bound has the identical meaning in either presentation -/
namespace Presented

attribute [local instance] row_quasi

def poleBound (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (J : X.IdealSheafData) (w : ℕ → ℕ) (m : ℕ)
    (L : InvertibleSheaf X) (r : ℕ) : Prop :=
  ∃ b, b + r ≤ m ∧ anyBound K M J w (m-1) L b

theorem poleBound.iff [IsAlgClosed K] [CharZero K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    {w : ℕ → ℕ} (k : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (L : InvertibleSheaf X) (m r : ℕ) :
    poleBound K M p.ker w m L r ↔
      ∃ S : LineExtension.Rows M, weightedDim K M p.ker L w (m-1) S + r ≤ m := by
  constructor
  · rintro ⟨b,l,h⟩
    obtain ⟨S,e⟩ := h.ordinary K p hp g d k s
    exact ⟨S,le_trans (Nat.add_le_add_right e r) l⟩
  rintro ⟨S,t⟩
  exact ⟨_,t,(anyBound.iff K p hp g d k s _ _ _).mpr ⟨S,le_rfl⟩⟩
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
