import EPIPaperICommonGermRows

/-! The same formal point and adapted frame compute all degrees in one extension. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
  (t : Branch.AtTrace (K:=K) I S) (B : Chart j π L.obj)
  (h : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain)
attribute [local instance] openAlgebra


include h in
theorem germRows_order [QuasiSeparatedSpace X]
    (x : sections K j π I u₀ m L.obj) (i : Fin (m+1)) :
    PowerSeries.X ^ u₀ i ∣ germRows t B h m x.val i :=
  t.orders h B.affine (x.property B.domain B.affine (unitFrame _) B.pair B.good B.twist i)

theorem local_rows [IsIntegral X] [QuasiSeparatedSpace X]
    (a : (ShortComplex.mk j π z).ShortExact) (L : InvertibleSheaf X)
    (t : Branch.AtTrace (K:=K) I S) :
    ∃ B : Chart j π L.obj, ∃ h : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ B.domain,
      ∀ (m : ℕ), Function.Injective (germRows t B h m) ∧
      ∀ (u₀ : ℕ → ℕ) (x : sections K j π I u₀ m L.obj) (i : Fin (m+1)),
        PowerSeries.X ^ u₀ i ∣ germRows t B h m x.val i := by
  have e : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ (⊤ : X.Opens) := trivial
  obtain ⟨_,⟨B,rfl⟩,u,_⟩ := Opens.isBasis_iff_nbhd.mp (cover a L) e
  exact ⟨B,u,fun m => ⟨germRows_injective t B u a m,fun _ => germRows_order t B u⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
