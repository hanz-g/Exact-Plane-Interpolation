import EPIPaperICommonOverlapSplitColumns
import EPIPaperICommonLineCoverDirectImage

/-! I, §7.1. Recover the normalized target, its full comparison morphism and the marking by testing each local coefficient on the scaled vector. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}

section
/-! I, §7.1. Assemble all column maps and evaluate them on actual sections. -/
open CategoryTheory.Limits LineCover
variable {Y : Scheme.{u}} {ν : X ⟶ Y} {F : Y.Modules} {T : Y.Opens}
  {r : Γ(X,U ⊓ O)}

variable {G : ι → X.Modules}

def collect (d : ∀ i, F ⟶ (pushforward ν).obj (G i)) :
    F ⟶ (pushforward ν).obj (∏ᶜ G) :=
  Pi.lift d ≫ (PreservesProduct.iso (pushforward ν) G).inv

theorem project_collect (d : ∀ i, F ⟶ (pushforward ν).obj (G i)) (i : ι) :
    collect d ≫ (pushforward ν).map (Pi.π G i) = d i := by
  have h : (PreservesProduct.iso (pushforward ν) G).hom ≫
      Pi.π (fun i => (pushforward ν).obj (G i)) i = (pushforward ν).map (Pi.π G i) := by
    rw [PreservesProduct.iso_hom,piComparison_comp_π]
  rw [← h,collect,Category.assoc,Iso.inv_hom_id_assoc]
  exact limit.lift_π (Fan.mk F d) (Discrete.mk i)

theorem collect_apply (d : ∀ i, F ⟶ (pushforward ν).obj (G i)) (s : Γ(F,T)) (i : ι) :
    components G (ν ⁻¹ᵁ T) (onImage (collect d) T s) i = onImage (d i) T s := by
  refine (component G (W:=ν ⁻¹ᵁ T) (onImage (collect d) T s) i).trans ?_
  exact (apply_after (collect d) (Pi.π G i) s).symm.trans
    (congrArg (fun p => onImage p T s) (project_collect d i))
end

section
/-! I, §7.1. Read the rescaled vectors in the comparison by checking their polynomial coefficients on the finite chart. -/
open CategoryTheory.Limits LineCover
variable {Y : Scheme.{u}} {ν : X ⟶ Y} {F : Y.Modules} {T : Y.Opens}
  {r : Γ(X,U ⊓ O)}
variable [Fintype ι] [DecidableEq ι] {f : ι → Γ(X,U ⊓ O)}

def diagram (d : ∀ k, Column ν F (f k)) :
    F ⟶ (pushforward ν).obj (∏ᶜ fun k => line (f k)) :=
  collect (G:=fun k => line (f k)) (fun k => (d k).glue)

theorem read_zero (p : M ⟶ chart U) (W : X.Opens) : read p W 0 = 0 :=
  map_zero ((sectionsFunctor W).map p).hom

theorem marked_image (u : ∀ k, IsUnit (f k)) (d : ∀ k, Column ν F (f k))
    (a : ∀ k, LineFrame (line (f k)) U)
    (one : ∀ k, read (left (f k)) U (a k).section₀ = 1)
    (j : ν ⁻¹ᵁ T ⟶ U) (s : Γ(F,T)) (i : ι)
    (e : ∀ k, (show Γ(X,slot U (ν ⁻¹ᵁ T)) from onImage (d k).lo T s) =
      if k = i then 1 else 0) :
    onImage (diagram d) T s = shrink _ j (basis a i) := by
  let G := fun k => line (f k)
  apply (components G (ν ⁻¹ᵁ T)).injective
  funext k
  have eq := collect_apply (G:=G) (fun k => (d k).glue) s k
  refine eq.trans ?_
  apply (read_bijective _ (left_iso (u k) j.le)).injective
  refine ((d k).first_read s).trans ((e k).trans ?_)
  erw [restrict_basis,show_basis]
  split
  · exact (read_one (one k) j).symm
  exact (read_zero _ _).symm
end

section
/-! I, §7.1. From the two polynomial descriptions of each column, construct the normalized target and the marked sheaf map, with the prescribed flag and clearing factors. -/
open CategoryTheory.Limits LineCover
variable {Y : Scheme.{u}} {ν : X ⟶ Y} {F : Y.Modules} {T : Y.Opens}
  {r : Γ(X,U ⊓ O)}
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [Fintype ι] [DecidableEq ι]
attribute [local instance] openAlgebra

theorem comparison (φ : Polynomial K ≃ₐ[K] Γ(X,U)) (ψ : Polynomial K ≃ₐ[K] Γ(X,O))
    (cov : U ⊔ O = ⊤)
    (t : Reciprocal ((baseMap (SplitChart.left U O)).comp φ.toRingEquiv.toRingHom)
      ((baseMap (SplitChart.right U O)).comp ψ.toRingEquiv.toRingHom))
    (d : ι → ℤ) (w : ∀ k, Column ν F (multiplier φ ψ (d k)))
    (j : ν ⁻¹ᵁ T ⟶ U) (L : (ι → Γ(Y,T)) ≃ₗ[Γ(Y,T)] (sectionsFunctor T).obj F)
    (x : Polynomial K →+* Γ(Y,T)) (D : ι → Γ(Y,T))
    (p : (ν.app T).hom.comp x = (baseMap j).comp φ.toRingEquiv.toRingHom)
    (e : ∀ i k, (show Γ(X,slot U (ν ⁻¹ᵁ T)) from onImage (w k).lo T (L (Pi.single i (D i)))) =
      if k = i then 1 else 0) :
    ∃ M : X.Modules, M.IsQuasicoherent ∧
      ∃ (a : AffineFrame K ι M U) (b : AffineFrame K ι M O)
        (ρ : F ⟶ (pushforward ν).obj M),
        Diagonal a b d ∧ ScaledBasis ρ j a L x D := by
  obtain ⟨u,m,a,b,one,h⟩ := split_bundle φ ψ cov t d
  refine ⟨_,m,⟨φ,basis a⟩,⟨ψ,basis b⟩,diagram w,h,p,?_⟩
  intro i
  exact marked_image u w a one j _ i (e i)
end

end
end EPI.FastChain.Overlap
