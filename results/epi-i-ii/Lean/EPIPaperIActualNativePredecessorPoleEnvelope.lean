import EPIPaperIActualNativeSaturatedFormalBinary
import EPIPaperIActualNativeFormalBinaryCoefficientZeroMark
import EPIPaperIActualWeightedPredecessorSpatialPoleKernel
import EPIPaperILocalDivision

/-! Native actual pole envelope of the predecessor in §6. The lower
vanishing and upper rank test concern the actual symmetric sections.
They imply regularity and the dimension bound of the actual binary image
at the very same spatial mark Q. No arbitrary pole space is assumed. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open EPI.Incidence.Coble.TwoWeights.Branch EPI.MovingZero
open EPIPaperI.ActualInitialWeightIdeals
open scoped AlgebraicGeometry Polynomial
open TopologicalSpace Module
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {V : X.Modules} [V.IsQuasicoherent]
variable {D M : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj}
variable {z : j ≫ q = 0}
variable {I I₀ : X.IdealSheafData} {U Q : X.Opens} {b : Pair V U}
variable {e : LineFrame D.obj U}

theorem actual_native_predecessor_pole_envelope
    [IsProper (X ↘ Spec (.of K))]
    (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (T : Branch.AtTrace (K:=K) I₀ K)
    (hQ : T.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ Q)
    (h₁ : IsAffineOpen U) (t : Adapted j q e b) (l₁ : LineFrame L.obj U)
    (hP : (I.support : Set X) ⊆ U)
    (hOff : U ≤ ((centre K ≫ T.g).ker).support.compl)
    (h₂ : IsAffineOpen Q) (b₂ : Pair V Q) (l₂ : LineFrame L.obj Q)
    (hU : (((centre K ≫ T.g).ker).support : Set X) ⊆ Q)
    (p₀ q₀ a₀ c₀ ef : ℕ)
    (lower : weighted j q I (order q₀ p₀ a₀ c₀) (a₀-1)
      (L.obj ⊗ ((centre K ≫ T.g).ker).sheaf) = ⊥)
    (upper : finrank K (actualSaturatedWeightedSections (K:=K) j q I
      (order q₀ p₀ a₀ c₀) (a₀-1) L.obj) + ef ≤ a₀) :
    let Z := (actualSaturatedWeightedSections (K:=K) j q I (order q₀ p₀ a₀ c₀) (a₀-1) L.obj).map
      (actualNativeFormalBinary T hQ h₂ b₂ l₂ (a₀-1))
    FiniteDimensional K Z ∧ finrank K Z + ef ≤ a₀ ∧ Binary.divide Z (Polynomial.C PowerSeries.X) = ⊥ := by
  let n := a₀-1
  let J := (centre K ≫ T.g).ker
  let F := symPow V n ⊗ L.obj
  let W := actualSaturatedWeightedSections (K:=K) j q I (order q₀ p₀ a₀ c₀) n L.obj
  let φ := actualNativeFormalBinary T hQ h₂ b₂ l₂ n
  let Z := W.map φ
  let E : FiniteLocallyFreeSheaf X := ⟨F,actual_saturated_symmetric_twist_finiteLocallyFree a L n⟩
  have : F.IsFinitePresentation := E.property.2
  have : F.IsQuasicoherent := E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property
  have := finite_cohomology_of_isProper K F 0
  have : Module.Finite K Γ(F,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X F)
  have : FiniteDimensional K W := inferInstance
  change FiniteDimensional K Z ∧ finrank K Z + ef ≤ a₀ ∧
    Binary.divide Z (Polynomial.C PowerSeries.X) = ⊥
  refine ⟨inferInstance,?_,(Binary.regular_iff Z).mpr ?_⟩
  · exact (Nat.add_le_add_right (Submodule.finrank_map_le φ W) ef).trans upper
  · intro y hy hz
    obtain ⟨s,hs,rfl⟩ := hy
    have hv (i : Fin (n+1)) : PowerSeries.constantCoeff (T.read hQ (coords h₂ b₂ l₂ s i)) = 0 := by
      have h := hz i.val
      change PowerSeries.X ∣ (φ s).coeff i.val at h
      rw [actual_native_formal_binary_coeff T hQ h₂ b₂ l₂ n s i,PowerSeries.X_dvd_iff] at h
      exact h
    have hzero : J.subschemeι.pullbackSectionsLE F ⊤ ⊤ J.subschemeι.preimage_top.ge s = 0 :=
      actual_native_formal_binary_zero_mark T hQ h₂ b₂ l₂ hU s hv
    obtain ⟨w,⟨hw,hw₀⟩,_⟩ :=
      (actual_weighted_predecessor_spatial_pole_kernel a L I J h₁ t l₁ hP hOff
        p₀ q₀ a₀ c₀ s).mp ⟨hzero,hs⟩
    have h0 := (Submodule.eq_bot_iff _).mp lower w hw₀
    rw [h0,map_zero] at hw
    rw [← hw,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
