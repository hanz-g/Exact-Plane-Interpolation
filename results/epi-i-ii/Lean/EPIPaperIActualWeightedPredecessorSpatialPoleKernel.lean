import EPIPaperIActualSaturatedSymmetricTwistBundle
import EPINativeClosedBundleSectionKernel
import EPIPaperIActualWeightedCoefficientLineMap
import EPIPaperICommonLiftOffSupport

/-! Actual W1(L(Q)) to W1(L) spatial pole kernel. The ideal term is the
same ideal at Q. Its inclusion is the identity in the canonical frame
off Q; hence the same powers of the actual marked ideal at P survive. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeClosedBundleSectionKernel
open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.TwoWeights.Lift
open EPIPaperI.ActualInitialWeightIdeals
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open TopologicalSpace
universe u
variable {X : Scheme.{u}} {V : X.Modules} [V.IsQuasicoherent]
variable {D M : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj}
variable {z : j ≫ q = 0} {U : X.Opens} {b : Pair V U}
variable {e : LineFrame D.obj U}
/-- Native spatial restriction of the predecessor, with every ordered
coefficient at the original thick marking retained. The pole twist is
removed by the actual ideal inclusion, not by a dimension comparison. -/
theorem actual_weighted_predecessor_spatial_pole_kernel
    (a : (ShortComplex.mk j q z).ShortExact)
    (L : InvertibleSheaf X) (I J : X.IdealSheafData)
    (h : IsAffineOpen U) (t : Adapted j q e b) (l : LineFrame L.obj U)
    (hP : (I.support : Set X) ⊆ U) (hOff : U ≤ J.support.compl)
    (p₀ q₀ a₀ c₀ : ℕ) (s : Γ(symPow V (a₀-1) ⊗ L.obj,⊤)) :
    (J.subschemeι.pullbackSectionsLE (symPow V (a₀-1) ⊗ L.obj)
        ⊤ ⊤ J.subschemeι.preimage_top.ge s = 0 ∧
      s ∈ weighted j q I (order q₀ p₀ a₀ c₀) (a₀-1) L.obj) ↔
    ∃! w : Γ(symPow V (a₀-1) ⊗ (L.obj ⊗ J.sheaf),⊤),
      (symPow V (a₀-1) ◁ includeIdeal L.obj J).app ⊤ w = s ∧
      w ∈ weighted j q I (order q₀ p₀ a₀ c₀) (a₀-1) (L.obj ⊗ J.sheaf) := by
  let n := a₀-1
  let F := symPow V n
  let T := F ⊗ L.obj
  let E : FiniteLocallyFreeSheaf X :=
    ⟨T,actual_saturated_symmetric_twist_finiteLocallyFree a L n⟩
  let g := includeIdeal L.obj J
  let C := α_ F L.obj J.sheaf
  let ψ := F ◁ g
  let B := includeIdeal T J
  have hα : ψ = C.inv ≫ B := by
    simp only [ψ,g,C,B,T,includeIdeal,whiskerLeft_comp,whiskerLeft_rightUnitor]
    have he := associator_inv_naturality_right F L.obj
      (show J.sheaf ⟶ (𝟙_ X.Modules) from J.sheafι)
    simpa only [Category.assoc] using
      congrArg (fun f : F ⊗ (L.obj ⊗ J.sheaf) ⟶ (F ⊗ L.obj) ⊗ (𝟙_ X.Modules) =>
        f ≫ (ρ_ (F ⊗ L.obj)).hom) he
  let eΓ : Γ(T ⊗ J.sheaf,⊤) ≃ₗ[Γ(X,⊤)] Γ(F ⊗ (L.obj ⊗ J.sheaf),⊤) :=
    ((sectionsFunctor (⊤ : X.Opens)).mapIso C).toLinearEquiv
  have hComp : C.hom ≫ ψ = B := by rw [hα,Iso.hom_inv_id_assoc]
  have hRead (w : Γ(T ⊗ J.sheaf,⊤)) : ψ.app ⊤ (eΓ w) = B.app ⊤ w := by
    change ψ.app ⊤ (C.hom.app ⊤ w) = B.app ⊤ w
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,hComp]
  have hKer : J.subschemeι.pullbackSectionsLE T ⊤ ⊤ J.subschemeι.preimage_top.ge s = 0 ↔
      ∃! w : Γ(T ⊗ J.sheaf,⊤), B.app ⊤ w = s :=
    actual_native_closed_bundle_section_kernel J E s
  have hLift : J.subschemeι.pullbackSectionsLE T ⊤ ⊤ J.subschemeι.preimage_top.ge s = 0 ↔
      ∃! w : Γ(F ⊗ (L.obj ⊗ J.sheaf),⊤), ψ.app ⊤ w = s := by
    rw [hKer]
    constructor
    · rintro ⟨w,hw,hu⟩
      refine ⟨eΓ w,(hRead w).trans hw,?_⟩
      intro v hv
      have he : B.app ⊤ (eΓ.symm v) = s :=
        (hRead (eΓ.symm v)).symm.trans ((congrArg
          (fun t : Γ(F ⊗ (L.obj ⊗ J.sheaf),⊤) => ψ.app ⊤ t)
          (eΓ.apply_symm_apply v)).trans hv)
      exact (eΓ.apply_symm_apply v).symm.trans (congrArg eΓ (hu _ he))
    · rintro ⟨w,hw,hu⟩
      refine ⟨eΓ.symm w,?_,?_⟩
      · exact (hRead (eΓ.symm w)).symm.trans ((congrArg
          (fun t : Γ(F ⊗ (L.obj ⊗ J.sheaf),⊤) => ψ.app ⊤ t)
          (eΓ.apply_symm_apply w)).trans hw)
      · intro v hv
        apply eΓ.injective
        exact (hu _ ((hRead v).trans hv)).trans (eΓ.apply_symm_apply w).symm
  obtain ⟨l',hl⟩ := off_support (I:=J) hOff l
  have hMono : Monotone (order q₀ p₀ a₀ c₀) := mono_order p₀ q₀ a₀ c₀
  have hWeight (w : Γ(F ⊗ (L.obj ⊗ J.sheaf),⊤)) :
      ψ.app ⊤ w ∈ weighted j q I (order q₀ p₀ a₀ c₀) n L.obj ↔
        w ∈ weighted j q I (order q₀ p₀ a₀ c₀) n (L.obj ⊗ J.sheaf) := by
    change Allowed j q I _ (ψ.app ⊤ w) ↔ Allowed j q I _ w
    rw [one_chart a h t l I hP hMono,one_chart a h t l' I hP hMono]
    exact Iff.of_eq (congrArg
      (fun c => c ∈ flag (I.ideal ⟨U,h⟩) (order q₀ p₀ a₀ c₀) n)
      (actual_coefficient_line_map_coords g h b l' l hl w))
  change (J.subschemeι.pullbackSectionsLE T ⊤ ⊤ J.subschemeι.preimage_top.ge s = 0 ∧
      s ∈ weighted j q I (order q₀ p₀ a₀ c₀) n L.obj) ↔
    ∃! w : Γ(F ⊗ (L.obj ⊗ J.sheaf),⊤),
      ψ.app ⊤ w = s ∧ w ∈ weighted j q I (order q₀ p₀ a₀ c₀) n (L.obj ⊗ J.sheaf)
  rw [hLift]
  constructor
  · rintro ⟨⟨w,hw,hu⟩,v⟩
    have hy : ψ.app ⊤ w ∈ weighted j q I (order q₀ p₀ a₀ c₀) n L.obj := by
      rw [hw]
      exact v
    refine ⟨w,⟨hw,(hWeight w).mp hy⟩,fun x hx => hu x hx.1⟩
  · rintro ⟨w,⟨hw,v⟩,hu⟩
    have hs : s ∈ weighted j q I (order q₀ p₀ a₀ c₀) n L.obj := by
      rw [← hw]
      exact (hWeight w).mpr v
    refine ⟨⟨w,hw,?_⟩,hs⟩
    intro x hx
    have hxW : ψ.app ⊤ x ∈ weighted j q I (order q₀ p₀ a₀ c₀) n L.obj := by
      rw [hx]
      exact hs
    exact hu x ⟨hx,(hWeight x).mp hxW⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
