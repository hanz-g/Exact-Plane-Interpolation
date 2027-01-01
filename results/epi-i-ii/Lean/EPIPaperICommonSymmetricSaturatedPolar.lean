import EPIPaperICommonSymmetricSaturatedPencil

/-! Reduction of the saturated bundle tests to the fixed fibre criterion -/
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

open EPIPaperI.ActualInitialWeightIdeals Module
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)


open Filter
variable (I : X.IdealSheafData) (e : LineFrame D.obj U)
variable (R : PowerSeries K → PowerSeries K → Submodule K (Binary K) → K → Prop)


variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]

theorem pencilAt.polar (e : LineFrame D.obj U) {u₀ : ℕ → ℕ} {a₀ : ℕ}
    {W₁ : Submodule K Γ(symPow V (a₀-1) ⊗ (D.obj ⊗ L.obj),⊤)} {y : K}
    (p : pencilAt τ b l I R e u₀ a₀ W₁ y) (ha : 0 < a₀) (d : Monotone u₀)
    (reg : Binary.Detects (W₁.map (actualNativeFormalBinary τ hQ h b (Lift.together e l) (a₀-1)))) :
    let B := (W₁.map (actualNativeFormalBinary τ hQ h b (Lift.together e l) (a₀-1))).map
      Binary.evaluate
    ∃ (r γ : PowerSeries K) (S : Submodule K (Binary K)), PowerSeries.constantCoeff r = y ∧
      IsUnit γ ∧ FiniteDimensional K S ∧ Binary.Polar r S B ∧ ∀ᶠ t in cofinite, R γ r S t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨M',j',q',z',a,w,O,f,g,c,hO,o,r,γ,p₁,p₂,p₃,p₄⟩ := p
  refine ⟨_,γ,_,p₁,p₃,native_finite τ hO g c (l.restrict f) a I u₀ (m+1),?_,p₄⟩
  exact transfer_polar τ hQ h b l hO g c f a o e r p₂ I d m reg
    (Submodule.map_mono w)

theorem nativePencil.apply {c : (centre K ≫ τ.g).ker.IsEffectiveCartier} {p₀ q₀ a₀ c₀ d : ℕ}
    (P : RationalSection K I)
    (base : (centre K ≫ τ.g) ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (off : (centre K ≫ τ.g) (IsLocalRing.closedPoint K) ∉ I.support)
    (ha : 0 < a₀) (p : nativePencil (L:=L) τ I R c p₀ q₀ a₀ c₀ d) :
    ∃ B : Submodule K (Polynomial K), FiniteDimensional K B ∧ finrank K B + d ≤ a₀ ∧
      ∀ᶠ y in cofinite, ∃ (r γ : PowerSeries K) (S : Submodule K (Binary K)),
        PowerSeries.constantCoeff r = y ∧ IsUnit γ ∧ FiniteDimensional K S ∧
        Binary.Polar r S B ∧ ∀ᶠ t in cofinite, R γ r S t := by
  obtain ⟨V',vq,M',j',q',z',a,m,u,U,h,b,e,l,hQ,k⟩ := p
  have t := native_bounds τ hQ h b l P base off c e a p₀ q₀ a₀ c₀ d m u
  let Z := (actualSaturatedWeightedSections (K:=K) j' q' I (order q₀ p₀ a₀ c₀)
    (a₀-1) ((withPole c).obj ⊗ L.obj)).map
      (actualNativeFormalBinary τ hQ h b (Lift.together e l) (a₀-1))
  have : FiniteDimensional K Z := t.1
  refine ⟨Z.map Binary.evaluate,inferInstance,?_,?_⟩
  · rw [t.2.2.no_loss]
    exact t.2.1
  filter_upwards [k] with y w
  exact pencilAt.polar τ hQ h b l I R e w ha (mono_order p₀ q₀ a₀ c₀) t.2.2

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
