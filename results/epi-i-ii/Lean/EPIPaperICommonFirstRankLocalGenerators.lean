import EPIPaperICommonFirstRankRegularCharts
import EPIPaperICommonLineCoverRestrictRelative

/-! I, §7.1. Check Laurent transitions only on affine generators and compare the two frames on basis elements at the mark. -/

namespace EPI.FastChain.FirstRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §7.1. Read actual coefficients on the four-punctured line. At the marked open only the basis vectors have to be checked. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}

def toMark (j : U ⟶ O) (α : OpenLine z ≃+* Γ(X,O)) :=
  (baseMap j).comp α.toRingHom

def reframe (D : Frame M U (Fin (m+1))) (P Q : Module.Basis Bool Γ(X,U) V) :
    Frame M U (Fin (m+1)) :=
  Module.Basis.ofEquivFun ((D.equivFun.trans (write Q m)).trans (write P m).symm)

theorem at_mark (j : U ⟶ O)
    (h : ∀ r, shrink M j (F r) = reframe D P Q r) (s : Γ(M,⊤)) :
    write P m (baseMap j ∘ inFrame F s) = write Q m (inFrame D s) := by
  have q : inFrame (reframe D P Q) s = baseMap j ∘ inFrame F s := by
    unfold inFrame
    rw [← nested M s O.leTop j U.leTop]
    exact semilinear_coordinates (shrink M j) F (reframe D P Q) h _
  rw [← q,inFrame,reframe,Module.Basis.equivFun_ofEquivFun]
  exact (write P m).apply_symm_apply (write Q m (inFrame D s))

def entry (F : Frame M O (Fin (m+1))) (α : OpenLine z ≃+* Γ(X,O))
    (s : Γ(M,⊤)) (i : ℕ) : OpenLine z :=
  if h : i < m+1 then α.symm (inFrame F s ⟨i,h⟩) else 0

theorem entry_at_mark (j : U ⟶ O) (α : OpenLine z ≃+* Γ(X,O))
    (h : ∀ r, shrink M j (F r) = reframe D P Q r) (s : Γ(M,⊤)) :
    write P m (fun i => toMark j α (entry F α s i.val)) = write Q m (inFrame D s) := by
  rw [← at_mark j h s]
  apply congrArg (write P m)
  funext i
  rw [entry,dite_eq_left i.isLt]
  exact congrArg (baseMap j) (α.apply_symm_apply (inFrame F s i))
end

section
/-! I, §7.1. Read the same coefficient from an affine neighbourhood of the node and from the complement. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}

/-- Restrict the open frame and a neighbourhood of a node to a common
affine open, then read the Laurent expansion on the chosen branch. -/
structure BranchChart (F : Frame M O (Fin (m+1))) (α : OpenLine z ≃+* Γ(X,O))
    (σ : RatFunc K →+* LaurentSeries K) where
  N : X.Opens
  W : X.Opens
  j : W ⟶ O
  k : W ⟶ N
  γ : Γ(X,W) →+* LaurentSeries K
  compatible : ∀ p, γ (baseMap j (α (algebraMap (Polynomial K) (OpenLine z) p))) = σ (rat p)
  regular : ∀ f, γ (baseMap k f) ∈ (seriesIn K).range
  basis : Frame M W (Fin (m+1))
  restrict : ∀ r, shrink M j (F r) = basis r

namespace BranchChart
variable (c : BranchChart F α σ)

theorem compare (x : OpenLine z) :
    c.γ (baseMap c.j (α x)) = σ (rational z x) := by
  let φ := σ.comp (algebraMap (Polynomial K) (RatFunc K))
  have k : IsUnit (φ (punctures z)) :=
    (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero (punctures_ne z))).map σ
  have u := transfer_unique k (c.γ.comp (toMark c.j α)) c.compatible
  have v := transfer_unique k (σ.comp (rational z))
    (fun p => congrArg σ (rational_eq (b:=z) p))
  exact DFunLike.congr_fun (u.trans v.symm) x

def read (v : Γ(M,c.N)) (i : Fin (m+1)) :=
  c.γ (c.basis.equivFun (shrink M c.k v) i)

theorem global (s : Γ(M,⊤)) (i : Fin (m+1)) :
    c.read (M.presheaf.map c.N.leTop.op s) i = σ (rational z (entry F α s i.val)) := by
  rw [← c.compare,entry,dite_eq_left i.isLt,α.apply_symm_apply]
  have h : shrink M c.k (M.presheaf.map c.N.leTop.op s) =
      shrink M c.j (M.presheaf.map O.leTop.op s) :=
    (nested M s c.N.leTop c.k c.W.leTop).trans (nested M s O.leTop c.j c.W.leTop).symm
  rw [read,h]
  exact congrArg c.γ (congrFun (semilinear_coordinates (shrink M c.j) F c.basis c.restrict
    (M.presheaf.map O.leTop.op s)) i)

end BranchChart
end

section
/-! I, §7.1. It suffices to test the regular frames on generators of the local module. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
namespace BranchChart
variable (c : BranchChart F α σ)

theorem read_add (x y : Γ(M,c.N)) (i : Fin (m+1)) :
    c.read (x+y) i = c.read x i + c.read y i := by
  unfold read
  erw [map_add,map_add,Pi.add_apply,map_add]

theorem read_smul (a : Γ(X,c.N)) (x : Γ(M,c.N)) (i : Fin (m+1)) :
    c.read (a • x) i = c.γ (baseMap c.k a) * c.read x i := by
  unfold read
  erw [map_smulₛₗ,_root_.map_smul,Pi.smul_apply,smul_eq_mul,map_mul]

def Tests (l : ℕ → ℤ) : Prop :=
  ∃ G : Set Γ(M,c.N), Submodule.span Γ(X,c.N) G = ⊤ ∧
    ∀ x ∈ G, ∀ i : Fin (m+1), Upstairs (l i.val) (c.read x i)

theorem Tests.section {c : BranchChart F α σ} {l : ℕ → ℤ} (h : c.Tests l)
    (x : Γ(M,c.N)) (i : Fin (m+1)) : Upstairs (l i.val) (c.read x i) := by
  obtain ⟨G,r,q⟩ := h
  have y : x ∈ Submodule.span Γ(X,c.N) G := by rw [r]; trivial
  unfold Upstairs
  induction y using Submodule.span_induction with
  | mem v hv => exact q v hv i
  | zero =>
    unfold read
    erw [map_zero,map_zero,Pi.zero_apply,map_zero,mul_zero]
    exact zero_mem _
  | add v w _ _ hv hw => rw [read_add,mul_add]; exact add_mem hv hw
  | smul a v _ hv => rw [read_smul,mul_left_comm]; exact mul_mem (c.regular a) hv

theorem Tests.global {c : BranchChart F α σ} {l : ℕ → ℤ} (h : c.Tests l)
    (s : Γ(M,⊤)) (i : ℕ) (hi : i < m+1) :
    Upstairs (l i) (σ (rational z (entry F α s i))) := by
  have v := h.section (M.presheaf.map c.N.leTop.op s) ⟨i,hi⟩
  rw [c.global] at v
  exact v

end BranchChart
end

section
/-! I, §7.1. Affine tests at the mark and at the four branches suffice for all sections, in both degrees. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}

theorem of_branches {a : Pole.Branches} {E : ℤ} {n : ℕ}
    (j : U ⟶ O) (mark : ∀ r, shrink M j (F r) = reframe D P Q r)
    (size : m+1 = n)
    (left : ∀ r, ∃ c : BranchChart F α (finiteSeries (a.pos r) (z r)), c.Tests (a.left r))
    (last : ∃ c : BranchChart F α (infinitySeries K (a.pos 2)),
      c.Tests (fun i => a.index 2 * E + a.last i)) :
    OnBranches D P Q (toMark j α) n a E := by
  intro s
  refine ⟨entry F α s,?_,entry_at_mark j α mark s⟩
  intro i hi
  have v : i < m+1 := hi.trans_eq size.symm
  exact ⟨fun r => (left r).choose_spec.global s i v,last.choose_spec.global s i v⟩
end

end
end EPI.FastChain.FirstRank
