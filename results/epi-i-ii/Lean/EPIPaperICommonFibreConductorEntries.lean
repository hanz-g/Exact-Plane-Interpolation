import EPIPaperICommonFibreRationalBranches

/-! I, §7.5. Branch evaluation on a direct image is semilinear over restriction of scalars. In pulled-back frames it acts on each coordinate separately. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! On sections the pullback of the normalization direct image is evaluated by the adjunction counit. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X}

theorem counit_sections (R : Y.Modules) (U : X.Opens)
    (v : Γ(R,g ⁻¹ᵁ U)) :
    ((pullbackPushforwardAdjunction g).counit.app R).app (g ⁻¹ᵁ U)
      (g.pullbackSections ((pushforward g).obj R) U v) = v := by
  have t := (pullbackPushforwardAdjunction g).right_triangle_components R
  exact ConcreteCategory.congr_hom (congrArg (fun q => Hom.app q U) t) v

namespace OverBranch
variable {g} (s : OverBranch g x)

def res (U : X.Opens) : Γ(Y,g ⁻¹ᵁ U) →+* Γ(Z,x ⁻¹ᵁ U) :=
  (s.y.appLE (g ⁻¹ᵁ U) (x ⁻¹ᵁ U) (by rcases s with ⟨y,rfl⟩; exact le_rfl)).hom

theorem evaluate_comp (y : Z ⟶ Y) (U : X.Opens)
    (v : Γ(lifted g V,g ⁻¹ᵁ U)) :
    ((OverBranch.mk y rfl : OverBranch g (y ≫ g)).evaluate V).app U v =
    ((pullbackComp y g).hom.app V).app ((y ≫ g) ⁻¹ᵁ U)
      (y.pullbackSections (lifted g V) (g ⁻¹ᵁ U) v) := by
  have k := pullbackComp_inv_comp_app_pullbackSections y g
    ((pullbackPushforwardAdjunction g).counit.app (lifted g V)) ((pullbackComp y g).hom.app V) U v
  rw [counit_sections] at k
  exact k

end OverBranch
end

section
/-! Evaluation respects the branch homomorphism on scalars and takes each column from the curve to its ordinary pullback. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X}

namespace OverBranch
variable {g} (s : OverBranch g x)

theorem evaluate_smul (r : Γ(Y,g ⁻¹ᵁ U)) (v : Γ(lifted g V,g ⁻¹ᵁ U)) :
    (s.evaluate V).app U (r • v) = s.res U r • (show Γ(lifted x V,x ⁻¹ᵁ U) from (s.evaluate V).app U v) := by
  rcases s with ⟨y,rfl⟩
  rw [evaluate_comp,evaluate_comp,map_smulₛₗ]
  have hr : (OverBranch.mk y rfl : OverBranch g (y ≫ g)).res U =
      (y.app (g ⁻¹ᵁ U)).hom := congrArg CommRingCat.Hom.hom y.appLE_eq_app
  rw [hr]
  exact Hom.app_smul ((pullbackComp y g).hom.app V) ((y.app (g ⁻¹ᵁ U)).hom r)
    (y.pullbackSections (lifted g V) (g ⁻¹ᵁ U) v)

theorem evaluate_section (v : Γ(V,U)) :
    (s.evaluate V).app U (sectionMap g V U v) = sectionMap x V U v :=
  ConcreteCategory.congr_hom (congrArg (fun q => Hom.app q U) (s.included V)) v

theorem evaluate_column (r : Γ(Y,g ⁻¹ᵁ U)) (v : Γ(V,U)) :
    (s.evaluate V).app U (r • sectionMap g V U v) =
      s.res U r • sectionMap x V U v := by
  exact (s.evaluate_smul (U := U) (V := V) r (sectionMap g V U v)).trans
    (congrArg (fun w : Γ(lifted x V,x ⁻¹ᵁ U) => s.res U r • w) (s.evaluate_section v))

end OverBranch
end

section
/-! In any pulled-back finite frame conductor evaluation acts entrywise by restriction of coefficients. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X}

namespace OverBranch
variable {g} (s : OverBranch g x)

def evaluateSections (V : X.Modules) (U : X.Opens) :
    Γ(lifted g V,g ⁻¹ᵁ U) →ₛₗ[s.res U] Γ(lifted x V,x ⁻¹ᵁ U) where
  toFun := (s.evaluate V).app U
  map_add' := map_add ((s.evaluate V).app U).hom
  map_smul' := s.evaluate_smul (V := V) (U := U)

theorem evaluate_coordinates {ι : Type*} [Fintype ι]
    (b : Module.Basis ι Γ(X,U) Γ(V,U))
    (c : Module.Basis ι Γ(Y,g ⁻¹ᵁ U) Γ(lifted g V,g ⁻¹ᵁ U))
    (d : Module.Basis ι Γ(Z,x ⁻¹ᵁ U) Γ(lifted x V,x ⁻¹ᵁ U))
    (bc : ∀ i, sectionMap g V U (b i) = c i)
    (bd : ∀ i, sectionMap x V U (b i) = d i)
    (w : Γ(lifted g V,g ⁻¹ᵁ U)) :
    d.equivFun ((s.evaluate V).app U w) = fun i => s.res U (c.repr w i) := by
  apply semilinear_coordinates (s.evaluateSections V U) c d _ w
  intro i
  rw [← bc,← bd]
  exact s.evaluate_section (b i)

end OverBranch
end

section
/-! Agreement of vector-valued sections at a node is the corresponding list of scalar equalities in any frame. -/
variable {Z : Scheme.{u}} {ι : Type*} {g}

namespace NodePair
variable (s t : NodePair g Z)

def Agrees (U : X.Opens) (r : Γ(Y,g ⁻¹ᵁ U)) : Prop := s.l.res U r = s.r.res U r

def ScalarEqualizer (s t : NodePair g Z) (U : X.Opens) : Prop :=
  ∀ r : Γ(Y,g ⁻¹ᵁ U), s.Agrees U r → t.Agrees U r →
    ∃! q : Γ(X,U), (g.app U).hom q = r

theorem entry_iff [Fintype ι] (b : Module.Basis ι Γ(X,U) Γ(V,U))
    (c : Module.Basis ι Γ(Y,g ⁻¹ᵁ U) Γ(lifted g V,g ⁻¹ᵁ U))
    (d : Module.Basis ι Γ(Z,s.x ⁻¹ᵁ U) Γ(lifted s.x V,s.x ⁻¹ᵁ U))
    (bc : ∀ i, sectionMap g V U (b i) = c i)
    (bd : ∀ i, sectionMap s.x V U (b i) = d i)
    (w : Γ(lifted g V,g ⁻¹ᵁ U)) :
    (s.l.evaluate V).app U w = (s.r.evaluate V).app U w ↔
    ∀ i, s.Agrees U (c.repr w i) := by
  erw [← d.equivFun.injective.eq_iff,s.l.evaluate_coordinates b c d bc bd,
    s.r.evaluate_coordinates b c d bc bd]
  exact funext_iff

end NodePair
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
