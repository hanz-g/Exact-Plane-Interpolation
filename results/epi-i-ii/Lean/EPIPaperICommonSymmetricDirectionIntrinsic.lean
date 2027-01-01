import EPIPaperICommonSymmetricDirectionAlongMark

/-! Jet conditions on global sections depend only on the distinguished line over the thickening of a rational mark -/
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

variable {D' M' : InvertibleSheaf X} {j' : D'.obj ⟶ V} {q' : V ⟶ M'.obj}
  {z' : j' ≫ q' = 0} {e : LineFrame D.obj U} {e' : LineFrame D'.obj U}
  {b c : Pair V U} {d : ℕ}

open Branch
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
  {I : X.IdealSheafData}


theorem weighted_by_direction (P : RationalSection K I) (L : InvertibleSheaf X)
    (a : (ShortComplex.mk j q z).ShortExact) (a' : (ShortComplex.mk j' q' z').ShortExact)
    (p : (pullback (I^d).subschemeι).map (j ≫ q') = 0)
    {u₀ : ℕ → ℕ} (g : Monotone u₀) (s : ∀ i, u₀ (i+1) ≤ u₀ i + d) (m : ℕ) :
    weighted j q I u₀ m L.obj = weighted j' q' I u₀ m L.obj := by
  let w := P.x (IsLocalRing.closedPoint K)
  obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := Opens.isBasis_iff_nbhd.mp (saturated_cover a L)
    (show w ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨_,⟨k,rfl⟩,hk,v⟩ := Opens.isBasis_iff_nbhd.mp (saturated_cover a' L) hi
  obtain ⟨x,_⟩ := i.good.projects
  obtain ⟨b,t⟩ := adapted_exists a k.affine (i.line.restrict (homOfLE v))
    (x.restrict (homOfLE v))
  exact same_weighted a a' k.affine t k.good k.twist I (P.contains hk)
    g s (direction_entry t k.good z' k.affine I p) m

theorem order_by_direction (P : RationalSection K I) (L : InvertibleSheaf X)
    (a : (ShortComplex.mk j q z).ShortExact) (a' : (ShortComplex.mk j' q' z').ShortExact)
    (p : (pullback (I^d).subschemeι).map (j ≫ q') = 0)
    {q₀ p₀ : ℕ} (b : q₀ ≤ d*p₀) (a₀ c₀ m : ℕ) :
    actualSaturatedWeightedSections (K:=K) j q I (order q₀ p₀ a₀ c₀) m L.obj =
      actualSaturatedWeightedSections (K:=K) j' q' I (order q₀ p₀ a₀ c₀) m L.obj := by
  ext t
  change t ∈ weighted _ _ _ _ _ _ ↔ t ∈ weighted _ _ _ _ _ _
  rw [weighted_by_direction P L a a' p (mono_order _ _ _ _) (order_step b a₀ c₀)]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
