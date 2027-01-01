import EPIPaperIScalarTransferAligned

/-! If all monomial lines coincide, the last projection of the scalar kernel contains all sections vanishing to the order of the shortest row. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

variable {O : X.Opens} {V : X.Modules}
    {b : LineFrame T U} {b' : LineFrame T O} {e : LineFrame V U} {e' : LineFrame V O}
    {f : O ⟶ U} {a : Γ(X,O)}
variable (j : P.obj ≅ M.obj)


variable {s : ℕ → ℤ}

theorem LineAtlas.realize_last [IsIntegral X] [QuasiSeparatedSpace X] (w : Stair m s)
    (x : Γ((scalarLine P M L m (Fin.last m).val).obj,⊤))
    (h : PowerSeries.X ^ (s 0).toNat ∣ (c.aligned j).read (Fin.last m) x) :
    ∃ y ∈ LinearMap.ker (c.matrix m s), y (Fin.last m) = x := by
  let a := c.aligned j
  choose z e using fun i : Fin (m+1) => c.copy j (Fin.last m) i x
  let t := a.read (Fin.last m) x
  let y : scalarSections P M L m := fun i => (m.choose i.val : K) • z i
  have f : a.rows m y = pureTop m t := by
    funext i
    rw [pureTop_entry]
    change a.read i ((m.choose i.val : K) • z i) = _
    rw [_root_.map_smul]
    exact congrArg (fun k => (m.choose i.val : K) • k) (e i)
  have g : y ∈ LinearMap.ker (a.matrix m s) := by
    apply (mem_jets _ _ (a.rows m) y).mpr
    rw [f]
    apply pureTop_test
    simpa only [weights,Nat.sub_self] using h
  obtain ⟨u,q,r⟩ := c.lift_aligned j w y g
  refine ⟨u,q,r.trans (a.read_injective (Fin.last m) ?_)⟩
  exact (congrFun f (Fin.last m)).trans (pureTop_last m t)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
