import EPIPaperICommonSymmetricSaturatedSamePoint

/-! A single residue subspace works after arbitrary shrinking through Q and a change of positive-order terms -/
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

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

variable (hO : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O)
  (g : IsAffineOpen O) (c : Pair V O) (f : O ⟶ U)
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)


open TauCeti.AlgebraicGeometry.Scheme.Modules
theorem restrict_together (e : LineFrame D.obj U) :
    (Lift.together e l).restrict f = Lift.together (e.restrict f) (l.restrict f) := by
  have i : ∀ x y : LineFrame (D.obj ⊗ L.obj) O, x.section₀ = y.section₀ → x = y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ rfl
    rfl
  apply i
  exact map_tmulRight D.obj f l.section₀ e.section₀

theorem transfer_polar [IsIntegral X] [QuasiSeparatedSpace X]
    (a : (ShortComplex.mk j q z).ShortExact) (p : SameAtPole τ b hO c f)
    (e : LineFrame D.obj U) (r : Γ(X,O))
    (k : j.app O (e.restrict f).section₀ = c true - r • c false)
    (I : X.IdealSheafData) (d : Monotone u₀) (m : ℕ)
    {Z : Submodule K (Binary K)}
    (d₀ : Binary.Detects Z)
    (sub : (actualSaturatedWeightedSections (K:=K) j q I u₀ m (D.obj ⊗ L.obj)).map
        (actualNativeFormalBinary τ hQ h b (Lift.together e l) m) ≤ Z) :
    Binary.Polar (τ.read hO r)
      ((actualSaturatedWeightedSections (K:=K) j q I u₀ (m+1) L.obj).map
        (actualNativeFormalBinary τ hO g c (l.restrict f) (m+1))) (Z.map Binary.evaluate) := by
  intro x hx
  rw [← Binary.mem_divide,native_division τ hO g c (l.restrict f) (e.restrict f) r k a I d,
    ← restrict_together] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  have v := same_fibre τ hQ h b hO g c f p (Lift.together e l) s
  have w := sub (Submodule.mem_map_of_mem hs)
  refine ⟨⟨_,w,v.symm⟩,fun u => ?_⟩
  have zero := d₀ _ w ((Binary.zero_fibre _).mp (v.symm.trans u))
  have t := native_injective (L:=D ⊗ L) τ hQ h b (Lift.together e l) a m
    (zero.trans (map_zero _).symm)
  rw [t,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
