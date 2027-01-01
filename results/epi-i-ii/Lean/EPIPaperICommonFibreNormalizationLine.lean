import EPIPaperICommonFibreColumnCover

/-! I, §7.5. From realizations of compatible polynomial pairs to an everywhere nonzero line map with the prescribed direction on the third infinitesimal neighbourhood. -/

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
/-! A polynomial congruence on either component pulls back to a congruence of an arbitrary component in a second frame. -/
open Polynomial
variable {K : Type u} [Field K] {f p a b : Polynomial K} {x : K}
    (φ : Polynomial K →+* Γ(X,U)) (I : Ideal Γ(X,U)) (n : ℕ)
    (v w : Pair V U)

theorem mark_congruence (h : φ (Polynomial.X - C x) ∈ I)
    (ha : (Polynomial.X - C x)^n ∣ f - a) :
    φ f - φ a ∈ I ^ n := by
  rw [← map_sub]
  apply Ideal.mem_of_dvd _ (map_dvd φ ha)
  rw [map_pow]
  exact Ideal.pow_mem_pow h n

theorem mark_transfer (h : φ (Polynomial.X - C x) ∈ I)
    (ha : (Polynomial.X - C x)^n ∣ f - a) (hb : (Polynomial.X - C x)^n ∣ p - b)
    (dir : w.repr (φ a • v false + φ b • v true) true ∈ I^n) :
    w.repr (φ f • v false + φ p • v true) true ∈ I^n := by
  have y := mark_congruence φ I n h ha
  have z := mark_congruence φ I n h hb
  let t := w.coord true
  have hs : t (φ f • v false + φ p • v true) - t (φ a • v false + φ b • v true) ∈ I^n := by
    rw [map_add,map_add,t.map_smul,t.map_smul,t.map_smul,t.map_smul,
      add_sub_add_comm,← sub_smul,← sub_smul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ y) (Ideal.mul_mem_right _ _ z)
  exact (Submodule.sub_mem_iff_left _ dir).mp hs
end

section
/-! A single nonzero pair at a branch, expressed in the actual residue field fibre, suffices. No trivialization through that node is required. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} {j : B.obj ⟶ V}
    {K : Type u} [Field K]

def BranchValue (j : B.obj ⟶ V) (x : X) (a b : K) : Prop :=
  let f := X.fromSpecResidueField x
  ∃ (v : Γ((pullback f).obj B.obj,⊤))
    (r : Pair ((pullback f).obj V) ⊤) (φ : K →+* Γ(Spec (X.residueField x),⊤)),
      ((pullback f).map j).app ⊤ v = φ a • r false + φ b • r true

theorem BranchValue.nonzero {x : X} {a b : K} (v : BranchValue (B:=B) j x a b)
    (u : a ≠ 0 ∨ b ≠ 0) : (pullback (X.fromSpecResidueField x)).map j ≠ 0 := by
  obtain ⟨s,r,φ,h⟩ := v
  intro z
  rw [z] at h
  have t : φ a • r false + φ b • r true = 0 := h.symm
  have k := congrArg r.repr t
  rw [map_add,r.repr.map_smul,r.repr.map_smul,r.repr_self,r.repr_self,map_zero] at k
  rcases u with u|u
  · apply (show φ a ≠ 0 from (map_ne_zero_iff φ φ.injective).mpr u)
    simpa [Finsupp.single_apply] using DFunLike.congr_fun k false
  · apply (show φ b ≠ 0 from (map_ne_zero_iff φ φ.injective).mpr u)
    simpa [Finsupp.single_apply] using DFunLike.congr_fun k true
end

section
/-! State the descent input only as equalities of values in the residue fibres and coordinate readings off the four branches. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} {j : B.obj ⟶ V}
    {K : Type u} [Field K]
open Polynomial EPI.FastChain.Interpolation
variable (ends : Fin 4 → Y) {d e : ℕ} (x : Option (Fin 4) → K)
    (A D : Fin 4 → K) (v : Γ(B.obj,U)) (b : Pair V U) (φ : Polynomial K →+* Γ(X,U))

structure RealizedColumns (j : B.obj ⟶ V) (d e : ℕ) (f p : Polynomial K) : Prop where
  node : ∀ i, BranchValue (B:=lineOn g B) ((pullback g).map j) (ends i)
    (f.eval (x (some i))) (p.eval (x (some i)))
  away : ∀ y : Y, y ∉ Set.range ends →
    ReadsAt (B:=lineOn g B) ((pullback g).map j) y f p ∨
    ReadsAt (B:=lineOn g B) ((pullback g).map j) y (reflect d f) (reflect e p)
  mark : j.app U v = φ f • b false + φ p • b true

theorem RealizedColumns.free [V.IsQuasicoherent] (surj : Function.Surjective g)
    {f p : Polynomial K} (t : Generating d e f p)
    (w : ∀ i, f.eval (x (some i)) ≠ 0 ∨ p.eval (x (some i)) ≠ 0)
    (r : RealizedColumns (B:=B) g ends x v b φ j d e f p) : FibreNonzero (B:=B) j :=
  free_from_columns (B:=B) g surj t ends (fun i => (r.node i).nonzero (w i)) r.away
end

section
/-! For arbitrary prescribed vectors at the four branches, the only required descent is on compatible polynomial pairs. Nonvanishing and the marked direction are then automatic. -/
open TauCeti.AlgebraicGeometry Presented
variable {B : InvertibleSheaf X} {j : B.obj ⟶ V}
    {K : Type u} [Field K]
open Polynomial EPI.FastChain.Interpolation
variable (ends : Fin 4 → Y) {d e : ℕ} (x : Option (Fin 4) → K)
    (A D : Fin 4 → K) (v : Γ(B.obj,U)) (b : Pair V U) (φ : Polynomial K →+* Γ(X,U))

theorem normalization_line [V.IsQuasicoherent] [Infinite K]
    (surj : Function.Surjective g) (inj : Function.Injective x)
    (unit : ∀ i, A i ≠ 0 ∨ D i ≠ 0)
    {a c : Polynomial K} (z : a.eval (x none) ≠ 0 ∨ c.eval (x none) ≠ 0)
    (hd : 7 ≤ d) (he : 7 ≤ e)
    (realize : ∀ f p : Polynomial K, f.natDegree ≤ d → p.natDegree ≤ e →
      (∀ i, f.eval (x (some i)) = A i ∧ p.eval (x (some i)) = D i) →
      ∃ j : B.obj ⟶ V, RealizedColumns (B:=B) g ends x v b φ j d e f p)
    (w : Pair V U) (I : Ideal Γ(X,U)) (h : φ (Polynomial.X - C (x none)) ∈ I)
    (dir : w.repr (φ a • b false + φ c • b true) true ∈ I^3) :
    ∃ j : B.obj ⟶ V, FibreNonzero (B:=B) j ∧
      w.repr (j.app U v) true ∈ I^3 := by
  obtain ⟨f,p,t,u,r,y⟩ := normalization x inj A D unit z hd he
  obtain ⟨j,hj⟩ := realize f p t.first t.second y
  refine ⟨j,RealizedColumns.free (B:=B) g ends x v b φ surj t (fun i => ?_) hj,?_⟩
  · rw [(y i).1,(y i).2]
    exact unit i
  rw [hj.mark]
  exact mark_transfer φ I 3 b w h u r dir
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
