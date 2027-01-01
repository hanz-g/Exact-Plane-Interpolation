import EPIActualNativeTwoGeneratedReesMarkedAcyclicBasis

namespace EPI.NativeTwoGeneratedReesStructureAcyclic
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w

theorem literal_actual_native_two_generated_marked_structure_acyclic_basis
    {X Y : Scheme.{u}} (p : X ⟶ Y) (W : Y.Opens) (off : W.toScheme ⟶ X)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι p)
    {ι : Type w} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (a b : ∀ i, A i) (ha : ∀ i, a i ∈ J i) (hb : ∀ i, b i ∈ J i)
    (hJ : ∀ i, Ideal.span ({a i,b i} : Set (A i)) = J i)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X) [∀ i, IsOpenImmersion (l i)]
    (H : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCov : W ⊔ (⨆ i, (u i).opensRange) = ⊤) :
    let B := Sum {V : Y.affineOpens // V.val ≤ W} (Σ i : ι, A i)
    let E : B → Y.Opens := fun b => match b with
      | Sum.inl V => V.val.val
      | Sum.inr ⟨i,g⟩ => u i ''ᵁ PrimeSpectrum.basicOpen g
    Opens.IsBasis (Set.range E) ∧
      ∀ b n, Subsingleton (cohomologyOn (SheafOfModules.unit X.ringCatSheaf) (n+1)
        (p ⁻¹ᵁ E b)) :=
  actual_native_two_generated_marked_structure_acyclic_basis
    p W off Hoff A J a b ha hb hJ u l H hCov

end
end EPI.NativeTwoGeneratedReesStructureAcyclic
