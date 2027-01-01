import EPIPaperICommonWindowAutomaticHypotheses
import EPIPaperICommonFastRankComplement093

/-! I, §6. An arbitrary prescribed subspace defines an open condition on extension classes. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Changing the representative preserves the fixed last quotient test. -/
open CategoryTheory MonoidalCategory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules BinaryFrame
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Hartogs Filter EPI.ActualNormalConnecting LineExtension
open EPI.Incidence.Coble.CurveEuler
open AffineParameters Scheme.IdealSheafData
attribute [local instance] openAlgebra globalSectionsBaseModule cohomologyBaseModule row_quasi
attribute [local instance 2100] Field.toCommRing AffineParameters.zariski
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {M : InvertibleSheaf X} (I : X.IdealSheafData) (L : InvertibleSheaf X)
  (w : ℕ → ℕ) (m : ℕ) (U : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤))

/-- Test the last quotient against a prescribed space, requiring
injectivity as well as disjointness. -/
def AvoidsLast (R : LineExtension.Rows M) : Prop :=
  ∀ x : Γ(symPow R.E m ⊗ L.obj,⊤), x ∈ BinaryFrame.weighted R.i R.p I w m L.obj →
    (project R.p m L.obj).app ⊤ x ∈ U → x = 0

variable {I L w m U} {R S : LineExtension.Rows M}
theorem AvoidsLast.transport (h : AvoidsLast I L w m U S) (e : R.Same S) :
    AvoidsLast I L w m U R := by
  obtain ⟨g,i,p⟩ := e
  intro x y t
  have l : g.inv ≫ R.p = S.p := by rw [← p,Iso.inv_hom_id_assoc]
  have a := h _ (match_weighted R.short g i l y)
  have b : (project g.hom m L.obj ≫ project S.p m L.obj).app ⊤ x ∈ U := by
    rwa [project_comp,p]
  let T := ((sectionsFunctor (⊤ : X.Opens)).mapIso ((symTwist X m L.obj).mapIso g)).toLinearEquiv
  exact T.injective ((a b).trans T.map_zero.symm)

variable (I L w m U)
def AvoidsClass (x : Cohomology M.dual.obj 1) : Prop :=
  ∃ R : LineExtension.Rows M, poleRowClass M R = x ∧ AvoidsLast I L w m U R

theorem avoids_iff (S : LineExtension.Rows M) :
    AvoidsClass I L w m U (poleRowClass M S) ↔ AvoidsLast I L w m U S := by
  refine ⟨?_,fun h => ⟨S,rfl,h⟩⟩
  rintro ⟨R,e,h⟩
  exact h.transport ((same_iff M S R).mpr e.symm)
end

section
/-! A complementary subspace becomes a fixed constraint in the graph model. -/
open TauCeti CategoryTheory MonoidalCategory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules BinaryFrame
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Hartogs Filter EPI.ActualNormalConnecting LineExtension
open EPI.Incidence.Coble.CurveEuler
open AffineParameters Scheme.IdealSheafData
attribute [local instance] openAlgebra globalSectionsBaseModule cohomologyBaseModule row_quasi
attribute [local instance 2100] Field.toCommRing AffineParameters.zariski
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {M : InvertibleSheaf X} (I : X.IdealSheafData) (L : InvertibleSheaf X)
  (w : ℕ → ℕ) (m : ℕ) (U : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤))
variable {T : X.Modules} (E : EPI.ExtRow (𝟙_ X.Modules) T) (b : M.obj ⟶ T)
attribute [local instance] Presented.split_qc Presented.pull_qc
variable [E.E.IsQuasicoherent] [T.IsQuasicoherent]

omit [T.IsQuasicoherent] in
theorem graph_snd {J V : X.Modules} (Y : EPI.ExtRow J T) (p : V ⟶ T) :
    Presented.embed Y p ≫ biprod.snd = (Y.along p).p := by
  simp [Presented.embed,Preadditive.add_comp]
  erw [Category.assoc,biprod.inl_snd,Limits.comp_zero]

/-- In the ambient split bundle the map to the top line is fixed. -/
def fixedConstraint : Submodule K Γ(symPow (E.E ⊞ M.obj) m ⊗ L.obj,⊤) :=
  U.comap (BinaryFrame.linear K (project biprod.snd m L.obj))

theorem disjoint_iff_avoids (c : Presented.covered E M.obj L.obj) :
    Disjoint (fixedConstraint L m U E) (Presented.image E b K I w m L.obj) ↔
      AvoidsLast I L w m U (E.along b) := by
  let t := BinaryFrame.linear K (project (Presented.embed E b) m L.obj)
  have e (x : Γ(symPow (E.along b).E m ⊗ L.obj,⊤)) :
      t x ∈ fixedConstraint L m U E ↔ (project (E.along b).p m L.obj).app ⊤ x ∈ U := by
    change (project (Presented.embed E b) m L.obj ≫ project biprod.snd m L.obj).app ⊤ x ∈ U ↔ _
    rw [project_comp,graph_snd]
  rw [Submodule.disjoint_def]
  constructor
  · intro a x h y
    have r := a (t x) ((e x).mpr y) ⟨x,h,rfl⟩
    exact Presented.monic E b c m ⊤ (r.trans (map_zero t).symm)
  rintro a _ q ⟨x,h,rfl⟩
  exact (congrArg t (a x h ((e x).mp q))).trans (map_zero t)
end

section
/-! Use the fixed constraint in a polynomially moving family of graphs. -/
open CategoryTheory MonoidalCategory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules BinaryFrame
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Hartogs Filter EPI.ActualNormalConnecting LineExtension
open EPI.Incidence.Coble.CurveEuler
open AffineParameters Scheme.IdealSheafData
attribute [local instance] openAlgebra globalSectionsBaseModule cohomologyBaseModule row_quasi
attribute [local instance 2100] Field.toCommRing AffineParameters.zariski
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {M : InvertibleSheaf X} (I : X.IdealSheafData) (L : InvertibleSheaf X)
  (w : ℕ → ℕ) (m : ℕ) (U : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤))
variable {T : X.Modules} (E : EPI.ExtRow (𝟙_ X.Modules) T) (b : M.obj ⟶ T)
attribute [local instance] Presented.split_qc Presented.pull_qc
variable [E.E.IsQuasicoherent] [T.IsQuasicoherent]
variable [IsProper (X ↘ Spec (.of K))] {σ : Type} (a : σ → K)

theorem avoids_near (c : Presented.covered E M.obj L.obj)
    (v : σ → (M.obj ⟶ T)) (N : Finset σ) (k : Monotone w)
    (h : AvoidsLast I L w m U (E.along b)) :
    ∀ᶠ t in around a, AvoidsLast I L w m U (E.along (translated b v a N t)) := by
  let Y := fun t => Presented.image E (translated b v a N t) K I w m L.obj
  have e : Y a = Presented.image E b K I w m L.obj := by unfold Y; rw [translated_at]
  have := Presented.finite_space E K c m
  have p : ∀ᶠ t in around a, Disjoint (fixedConstraint L m U E) (Y t) := by
    refine open_disjoint a Y _ ?_ (by rw [e,disjoint_iff_avoids I L w m U E b c]; exact h)
    intro x r
    rw [e,Presented.membership E b K I c k] at r
    exact Presented.separate E b v a I w N x r
  filter_upwards [p] with t g
  exact (disjoint_iff_avoids I L w m U E _ c).mp g
end

section
/-! A fixed constraint on the last quotient defines an open locus of extension classes. -/
open CategoryTheory MonoidalCategory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules BinaryFrame
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Hartogs Filter EPI.ActualNormalConnecting LineExtension
open EPI.Incidence.Coble.CurveEuler
open AffineParameters Scheme.IdealSheafData
attribute [local instance] openAlgebra globalSectionsBaseModule cohomologyBaseModule row_quasi
attribute [local instance 2100] Field.toCommRing AffineParameters.zariski
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {M : InvertibleSheaf X} (I : X.IdealSheafData) (L : InvertibleSheaf X)
  (w : ℕ → ℕ) (m : ℕ) (U : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤))
open EPI.NativeMatchedPoleFirstOrder
variable [IsProper (X ↘ Spec (.of K))] {σ : Type} [Fintype σ]

/-- Test a fixed subspace over every affine parameter space of extension
classes. At a point of the locus lift the centre and the coordinate
vectors using a single sufficiently high pole. -/
theorem AvoidsClass.isOpen {J : X.IdealSheafData} (H : J.IsEffectiveCartier)
    (ac : Subsingleton (Cohomology ((poleRow H).E ⊗ M.dual.obj) 1))
    (k : Monotone w) (E : (σ → K) →ₗ[K] Cohomology M.dual.obj 1) :
    IsOpen {t | AvoidsClass I L w m U (E t)} := by
  classical
  apply AffineParameters.isOpen_iff.mpr
  intro a ha
  let Y : EPI.ExtRow (𝟙_ X.Modules) (cokernel (canonicalPole H)) := poleRow H
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Y.E :=
    (withPole H).property
  have : Y.E.IsQuasicoherent := inferInstanceAs ((withPole H).obj.IsQuasicoherent)
  have : (show X.Modules from cokernel (canonicalPole H)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_cokernel (canonicalPole H)
  have c : Presented.covered Y M.obj L.obj := Presented.patches Y
  obtain ⟨b,e⟩ := presentation_surjects (M:=M) Y ac (E a)
  choose v hv using fun i : σ => presentation_surjects (M:=M) Y ac (E (Pi.single i 1))
  change poleRowClass M (Y.along b) = E a at e
  change ∀ i, poleRowClass M (Y.along (v i)) = E (Pi.single i 1) at hv
  have g := (avoids_iff I L w m U (Y.along b)).mp (by rw [e]; exact ha)
  filter_upwards [avoids_near I L w m U Y b a c v Finset.univ k g] with t r
  refine ⟨_,(translated_value (M:=M) Y b v a Finset.univ t).trans ?_,r⟩
  have s : ∑ i, (t i - a i) • Pi.single i (1 : K) = t - a := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have l : E (t-a) = ∑ i, (t i - a i) • E (Pi.single i 1) := by
    rw [← s,map_sum]
    exact Finset.sum_congr rfl fun i _ => E.map_smul _ _
  refine (congrArg₂ (· + ·) e (Finset.sum_congr rfl fun i _ =>
    congrArg (fun x : Cohomology M.dual.obj 1 => (t i - a i) • x) (hv i))).trans ?_
  rw [← l,map_sub,add_comm,sub_add_cancel]
end

section
/-! One example suffices, in any coordinates on the class space. -/
open CategoryTheory MonoidalCategory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules BinaryFrame
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Hartogs Filter EPI.ActualNormalConnecting LineExtension
open EPI.Incidence.Coble.CurveEuler
open AffineParameters Scheme.IdealSheafData
attribute [local instance] openAlgebra globalSectionsBaseModule cohomologyBaseModule row_quasi
attribute [local instance 2100] Field.toCommRing AffineParameters.zariski
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {M : InvertibleSheaf X} (I : X.IdealSheafData) (L : InvertibleSheaf X)
  (w : ℕ → ℕ) (m : ℕ) (U : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤))
variable [IsProper (X ↘ Spec (.of K))] [IsIntegral X]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [Infinite K]

/-- A single example for the given U suffices, and the choice of U
precedes passage to the dense open set. -/
theorem generally_avoids (p : Spec (.of K) ⟶ X) (hp : p ≫ X ↘ Spec (.of K) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (k : Monotone w) (e : ∃ R : LineExtension.Rows M, AvoidsLast I L w m U R) :
    GeneralRows K M (AvoidsLast I L w m U) := by
  obtain ⟨R,r⟩ := e
  obtain ⟨H,y⟩ := high_pole (M:=M) p hp g d
  refine ⟨ten_basis p hp g d,fun E => ?_⟩
  let W := {t | AvoidsClass I L w m U (E t)}
  have i : IsOpen W := AvoidsClass.isOpen I L w m U H y k E.toLinearMap
  have n : W.Nonempty := ⟨E.symm (poleRowClass M R),R,(E.apply_symm_apply _).symm,r⟩
  refine ⟨W,i,n,AffineParameters.dense i n,?_⟩
  rintro t ⟨S,x,a⟩
  refine ⟨⟨S,x⟩,fun Y u => ?_⟩
  exact a.transport ((same_iff M Y S).mpr (u.trans x.symm))
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
