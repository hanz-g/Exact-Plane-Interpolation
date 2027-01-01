import EPIPaperICommonSymmetricReadTop
import EPIPaperICommonSymmetricIntegral
import EPIPaperICommonSymmetricOverField

/-! Keep the coefficient-line morphism in the native weighted symmetric
power. On the reference chart where the two frames agree through the
morphism, all original ordered coefficient tests are unchanged. On the
integral curve this gives an actual injection of the weighted sections. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
variable {X : Scheme.{u}} {V T T' : X.Modules} [V.IsQuasicoherent]
variable {U : X.Opens} {m : ℕ}

theorem actual_coefficient_line_map_coords (g : T ⟶ T') (h : IsAffineOpen U)
    (b : Pair V U) (l : LineFrame T U) (l' : LineFrame T' U)
    (hl : g.app U l.section₀ = l'.section₀) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l' ((symPow V m ◁ g).app ⊤ s) = coords h b l s := by
  apply (LinearEquiv.symm_apply_eq (localForm h b l' m)).mpr
  change (symPow V m ⊗ T').presheaf.map U.leTop.op
      ((symPow V m ◁ g).app ⊤ s) = frame V h l' m (write b m (coords h b l s))
  rw [← Hom.naturality_apply,← reconstruct h b l s,frame_eq,frame_eq,
    whiskerLeft_app_tmulRight,hl]

variable {M L L' : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj}
variable {z : j ≫ q = 0}
variable {b : Pair V U} {e : LineFrame (𝟙_ X.Modules) U}

theorem actual_coefficient_line_map_weighted_iff
    (a : (ShortComplex.mk j q z).ShortExact) (g : L.obj ⟶ L'.obj)
    (h : IsAffineOpen U) (t : Adapted j q e b)
    (l : LineFrame L.obj U) (l' : LineFrame L'.obj U) (hl : g.app U l.section₀ = l'.section₀)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) {u₀ : ℕ → ℕ} (d : Monotone u₀)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    (symPow V m ◁ g).app ⊤ s ∈ weighted j q I u₀ m L'.obj ↔
      s ∈ weighted j q I u₀ m L.obj := by
  change Allowed j q I u₀ ((symPow V m ◁ g).app ⊤ s) ↔ Allowed j q I u₀ s
  rw [one_chart a h t l' I p d, one_chart a h t l I p d,
    actual_coefficient_line_map_coords g h b l l' hl s]

variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]

def actualWeightedCoefficientLineMap
    (a : (ShortComplex.mk j q z).ShortExact) (g : L.obj ⟶ L'.obj)
    (h : IsAffineOpen U) (t : Adapted j q e b)
    (l : LineFrame L.obj U) (l' : LineFrame L'.obj U) (hl : g.app U l.section₀ = l'.section₀)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) {u₀ : ℕ → ℕ} (d : Monotone u₀)
    (m : ℕ) :
    sections K j q I u₀ m L.obj →ₗ[K] sections K j q I u₀ m L'.obj :=
  ((linear K (symPow V m ◁ g)).domRestrict _).codRestrict _
    (fun s => (actual_coefficient_line_map_weighted_iff a g h t l l' hl I p d s.val).mpr s.property)

theorem actual_weighted_coefficient_line_map_injective [IsIntegral X]
    (a : (ShortComplex.mk j q z).ShortExact) (g : L.obj ⟶ L'.obj)
    (h : IsAffineOpen U) (t : Adapted j q e b)
    (l : LineFrame L.obj U) (l' : LineFrame L'.obj U) (hl : g.app U l.section₀ = l'.section₀)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) {u₀ : ℕ → ℕ} (d : Monotone u₀)
    (m : ℕ) (hne : Nonempty U) :
    Function.Injective (actualWeightedCoefficientLineMap (K:=K) a g h t l l' hl I p d m) := by
  intro x y he
  apply Subtype.ext
  apply detects a L m U.leTop hne
  apply (localForm h b l m).symm.injective
  have he' := congrArg Subtype.val he
  change (symPow V m ◁ g).app ⊤ x.val = (symPow V m ◁ g).app ⊤ y.val at he'
  change coords h b l x.val = coords h b l y.val
  exact (actual_coefficient_line_map_coords g h b l l' hl x.val).symm.trans
    ((congrArg (coords h b l') he').trans (actual_coefficient_line_map_coords g h b l l' hl y.val))

theorem actual_weighted_coefficient_line_predecessor_zero [IsIntegral X]
    (a : (ShortComplex.mk j q z).ShortExact) (g : L.obj ⟶ L'.obj)
    (h : IsAffineOpen U) (t : Adapted j q e b)
    (l : LineFrame L.obj U) (l' : LineFrame L'.obj U) (hl : g.app U l.section₀ = l'.section₀)
    (I : X.IdealSheafData) (p : (I.support : Set X) ⊆ U) {u₀ : ℕ → ℕ} (d : Monotone u₀)
    (m : ℕ) (hne : Nonempty U) (hn : sections K j q I u₀ m L'.obj = ⊥) :
    sections K j q I u₀ m L.obj = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro s hs
  let y : sections K j q I u₀ m L.obj := ⟨s,hs⟩
  let F := actualWeightedCoefficientLineMap (K:=K) a g h t l l' hl I p d m
  have hF : Function.Injective F :=
    actual_weighted_coefficient_line_map_injective (K:=K) a g h t l l' hl I p d m hne
  have hy : (F y).val = 0 :=
    (Submodule.eq_bot_iff _).mp hn (F y).val (F y).property
  have hz : F y = F 0 := by
    rw [map_zero]
    exact Subtype.ext hy
  exact congrArg Subtype.val (hF hz)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
