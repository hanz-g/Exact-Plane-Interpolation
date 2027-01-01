import EPIPaperICommonFibreConductorInterpolation
import EPIPaperICommonSymmetricPullFrame
import EPIPaperICommonSymmetricFrameIso

/-! I, §7.5. The node test on actual morphisms reduces to the two constant coefficient vectors on a source generator. -/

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
/-! An equality tested on one generator at the branch is already equality of the two fibre morphisms. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X} {O : Y.Opens}

theorem LineFrame.eq_on_gen (w : LineFrame T ⊤) {j k : T ⟶ V}
    (e : j.app ⊤ w.section₀ = k.app ⊤ w.section₀) : j = k := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨r,rfl⟩ := (w.frame U U.leTop).surjective z
  rw [Hom.app_smul,Hom.app_smul,Hom.naturality_apply,Hom.naturality_apply,e]

namespace OverBranch
variable {g} (s : OverBranch g x) (h : ⊤ ≤ s.y ⁻¹ᵁ O)

def sample (M : X.Modules) :
    Γ(lifted g M,O) →ₛₗ[(s.y.appLE O ⊤ h).hom] Γ(lifted x M,⊤) :=
  ((sectionsFunctor ⊤).map (s.cmp.inv.app M)).hom.comp
    (s.y.pullbackSectionsLE (lifted g M) O ⊤ h)

def fibreFrame (w : LineFrame (lifted g T) O) : LineFrame (lifted x T) ⊤ :=
  (w.over s.y h).via (s.cmp.symm.app T)

theorem sample_frame (w : LineFrame (lifted g T) O) :
    (s.fibreFrame h w).section₀ = s.sample h T w.section₀ := rfl

end OverBranch
end

section
/-! Evaluation of a normalized column commutes with passage to the node fibre. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X} {O : Y.Opens}

namespace OverBranch
variable {g} (s : OverBranch g x) (h : ⊤ ≤ s.y ⁻¹ᵁ O)

theorem value_sample (j : lifted g T ⟶ lifted g V) (v : Γ(lifted g T,O)) :
    (s.value j).app ⊤ (s.sample h T v) = s.sample h V (j.app O v) := by
  have eq : s.cmp.inv.app T ≫ s.value j =
      (pullback s.y).map j ≫ s.cmp.inv.app V := by
    rw [value,Iso.inv_hom_id_app_assoc]
  have a := congrArg (fun k => Hom.app k ⊤ (s.y.pullbackSectionsLE (lifted g T) O ⊤ h v)) eq
  rw [Hom.comp_app,Hom.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSectionsLE_naturality] at a
  exact a

variable {K : Type u} [Field K] (a : SplitChart K (lifted g T) (lifted g V) O)

def chartRing : Polynomial K →+* Γ(Z,⊤) := (s.y.appLE O ⊤ h).hom.comp a.φ

theorem at_coordinate (t : K)
    (u : s.chartRing h a Polynomial.X = s.chartRing h a (Polynomial.C t)) (f : Polynomial K) :
    s.chartRing h a f = s.chartRing h a (Polynomial.C (f.eval t)) := by
  let ψ := s.chartRing h a
  have e : ψ = (ψ.comp Polynomial.C).comp (Polynomial.evalRingHom t) := by
    apply Polynomial.ringHom_ext
    · intro k
      simp
    · simpa using u
  exact DFunLike.congr_fun e f

end OverBranch
end

section
/-! At an affine branch only the two prescribed scalar values survive in the fibre. -/
variable {Z : Scheme.{u}} {x : Z ⟶ X} {O : Y.Opens}

namespace OverBranch
variable {g} (s : OverBranch g x) (h : ⊤ ≤ s.y ⁻¹ᵁ O)

open Polynomial
variable {K : Type u} [Field K] (a : SplitChart K (lifted g T) (lifted g V) O)

def image (A D : K) : Γ(lifted x V,⊤) :=
  s.chartRing h a (C A) • s.sample h V (a.b false) +
    s.chartRing h a (C D) • s.sample h V (a.b true)

theorem value_column {j : lifted g T ⟶ lifted g V} {f p : Polynomial K}
    (r : a.Displays j f p) {t A D : K}
    (u : s.chartRing h a Polynomial.X = s.chartRing h a (C t))
    (hf : f.eval t = A) (hp : p.eval t = D) :
    (s.value j).app ⊤ (s.fibreFrame h a.v).section₀ = s.image h a A D := by
  rw [sample_frame,value_sample]
  unfold SplitChart.Displays at r
  rw [r]
  have e : s.sample h V (a.φ f • a.b false + a.φ p • a.b true) =
      s.chartRing h a f • s.sample h V (a.b false) +
      s.chartRing h a p • s.sample h V (a.b true) :=
    ((s.sample h V).map_add _ _).trans (congrArg₂ (· + ·)
      ((s.sample h V).map_smulₛₗ (a.φ f) (a.b false))
      ((s.sample h V).map_smulₛₗ (a.φ p) (a.b true)))
  refine e.trans ?_
  rw [s.at_coordinate h a t u f,s.at_coordinate h a t u p,hf,hp]
  rfl

end OverBranch
end

section
/-! A fixed compatibility between two constant columns forces equality of the two maps at the node. -/
open Polynomial
variable {Z : Scheme.{u}} {O : Y.Opens} {K : Type u} [Field K]
namespace NodePair
variable {g} (s : NodePair g Z) (a : SplitChart K (lifted g T) (lifted g V) O)

structure Compatible (t u A D E F : K) where
  hl : ⊤ ≤ s.l.y ⁻¹ᵁ O
  hr : ⊤ ≤ s.r.y ⁻¹ᵁ O
  x₁ : s.l.chartRing hl a Polynomial.X = s.l.chartRing hl a (C t)
  x₂ : s.r.chartRing hr a Polynomial.X = s.r.chartRing hr a (C u)
  scale : Γ(Z,⊤)
  source : (s.l.fibreFrame hl a.v).section₀ = scale • (s.r.fibreFrame hr a.v).section₀
  target : s.l.image hl a A D = scale • s.r.image hr a E F

theorem matches_of_compatible {t u A D E F : K} (h : s.Compatible a t u A D E F)
    {j : lifted g T ⟶ lifted g V} {f p : Polynomial K} (r : a.Displays j f p)
    (l : f.eval t = A ∧ p.eval t = D) (q : f.eval u = E ∧ p.eval u = F) :
    s.Matches j := by
  apply (s.l.fibreFrame h.hl a.v).eq_on_gen
  rw [s.l.value_column h.hl a r h.x₁ l.1 l.2,h.source,Hom.app_smul,
    s.r.value_column h.hr a r h.x₂ q.1 q.2,h.target]

end NodePair
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
