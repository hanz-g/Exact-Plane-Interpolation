import EPIActualNativeFrameDenominator
import Mathlib.Data.Finset.Lattice.Fold

/-! On finitely many actual framed affine opens, one power of the
same global scalar clears all the local denominators. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFrameDenominator
universe u w
variable {X : Scheme.{u}} {ι : Type w} [Fintype ι]

private abbrev rU (r : Γ(X,⊤)) (U : X.Opens) : Γ(X,U) :=
  X.presheaf.map U.leTop.op r

private theorem local_basicOpen_le_global (r : Γ(X,⊤)) (U : X.Opens) :
    X.basicOpen (rU r U) ≤ X.basicOpen r :=
  (X.basicOpen_res r U.leTop.op).le.trans inf_le_right

theorem exists_common_pow_clearing_framed_affines (M : X.Modules)
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (e : ∀ i, (show (U i).toScheme.Modules from SheafOfModules.unit (U i).toScheme.ringCatSheaf) ≅
      M.restrict (U i).ι)
    (r : Γ(X,⊤)) (s : Γ(M,X.basicOpen r)) :
    ∃ (N : ℕ) (a : ∀ i, Γ(M,U i)), ∀ i,
      M.presheaf.map (homOfLE (X.basicOpen_le (rU r (U i)))).op (a i) =
        (X.presheaf.map (homOfLE (X.basicOpen_le (rU r (U i)))).op (rU r (U i)))^N •
          M.presheaf.map (homOfLE (local_basicOpen_le_global r (U i))).op s := by
  classical
  let s₀ (i : ι) := M.presheaf.map (homOfLE (local_basicOpen_le_global r (U i))).op s
  choose n y hy using fun i =>
    exists_pow_smul_eq_restrict_on_framed_affine M (U i) (hU i) (e i) (rU r (U i)) (s₀ i)
  let N := Finset.univ.sup n
  refine ⟨N,fun i => (rU r (U i))^(N - n i) • y i,?_⟩
  intro i
  let f := rU r (U i)
  let D := X.basicOpen f
  let j : D ⟶ U i := homOfLE (X.basicOpen_le f)
  let c : Γ(X,D) := X.presheaf.map j.op f
  have hle : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  have hPow : X.presheaf.map j.op (f ^ (N - n i)) = c ^ (N - n i) :=
    map_pow (X.presheaf.map j.op).hom f (N - n i)
  have hm : c^n i • s₀ i = M.presheaf.map j.op (y i) := hy i
  have hread :
      M.presheaf.map j.op (f^(N - n i) • y i) = c^(N - n i) • M.presheaf.map j.op (y i) :=
    (M.map_smul j _ _).trans
      (congrArg (fun t : Γ(X,D) => t • M.presheaf.map j.op (y i)) hPow)
  exact hread.trans ((congrArg (fun t : Γ(M,D) => c^(N - n i) • t) hm.symm).trans
    ((smul_smul (c^(N - n i)) (c^n i) (s₀ i)).trans
      (congrArg (fun t : Γ(X,D) => t • s₀ i) (pow_sub_mul_pow c hle))))

end EPI.ActualNativeFrameDenominator
