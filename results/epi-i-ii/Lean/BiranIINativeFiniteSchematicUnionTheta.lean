import BiranIINativeFiniteSchematicUnionLineRow
import BiranIINativeSelectedClosedLineLinearEqualizer
import BiranIINativeModuleProductSections

/-! The actual sheaf arrow's Γ-map is precisely the manuscript's matching
difference (Θ), not just a linear map with the same dimension. No global
surjectivity is asserted. -/
namespace BiranII.NativeFiniteSchematicUnionTheta
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeFiniteSchematicUnionLineRow
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeModuleProductSections
open EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w uR uA uB uC uD

/-! Range transport for a genuinely cross-universe square: the actual product
sections are in Type u, while the indexed tuple lives in Type (max u w). -/
private def linearCokernelEquivAcrossUniverses
    {R : Type uR} {A : Type uA} {B : Type uB}
    {C : Type uC} {D : Type uD} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B] [Module R C] [Module R D]
    (f : A →ₗ[R] B) (g : C →ₗ[R] D)
    (a : A ≃ₗ[R] C) (b : B ≃ₗ[R] D) (h : ∀ x, b (f x) = g (a x)) :
    (B ⧸ LinearMap.range f) ≃ₗ[R] (D ⧸ LinearMap.range g) := by
  refine Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) b ?_
  ext t
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨a x, (h x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := a.surjective y
    exact ⟨f x, ⟨x, rfl⟩, h x⟩

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)

def nativeUnionMiddleSectionsMap :
    Γ(∏ᶜ nativeUnionComponent I J M,⊤) →ₗ[k]
      (nativeClosedGlobalLine I M × (∀ i, nativeClosedGlobalLine (J i) M)) :=
  (nativeActualGroundSectionsMap k (Pi.π (nativeUnionComponent I J M) none)).prod
    (LinearMap.pi fun i => nativeActualGroundSectionsMap k
      (Pi.π (nativeUnionComponent I J M) (some i)))

theorem actual_native_union_middle_sections_bijective :
    Function.Bijective (nativeUnionMiddleSectionsMap k I J M) := by
  let _ : Small.{u} (Option ι) := native_union_finite_index_small (Option ι)
  have hp := actual_native_module_product_sections_bijective (nativeUnionComponent I J M) (⊤ : X.Opens)
  constructor
  · intro a b hab
    apply hp.1
    funext o
    cases o with
    | none => exact congrArg Prod.fst hab
    | some i => exact congrFun (congrArg Prod.snd hab) i
  · intro ab
    let c : ∀ o : Option ι, Γ(nativeUnionComponent I J M o,⊤) := fun o =>
      match o with
      | none => ab.1
      | some i => ab.2 i
    obtain ⟨s,hs⟩ := hp.2 c
    exact ⟨s,Prod.ext (congrFun hs none) (funext fun i => congrFun hs (some i))⟩

def nativeUnionMiddleSectionsEquiv :
    Γ(∏ᶜ nativeUnionComponent I J M,⊤) ≃ₗ[k]
      (nativeClosedGlobalLine I M × (∀ i, nativeClosedGlobalLine (J i) M)) :=
  LinearEquiv.ofBijective (nativeUnionMiddleSectionsMap k I J M)
    (actual_native_union_middle_sections_bijective k I J M)

def nativeUnionSeamSectionsEquiv :
    Γ(∏ᶜ nativeUnionSeam I J M,⊤) ≃ₗ[k] (∀ i, nativeClosedGlobalLine (I ⊔ J i) M) := by
  letI : Small.{u} ι := native_union_finite_index_small ι
  exact LinearEquiv.ofBijective
    (LinearMap.pi fun i => nativeActualGroundSectionsMap k (Pi.π (nativeUnionSeam I J M) i))
    (actual_native_module_product_sections_bijective (nativeUnionSeam I J M) (⊤ : X.Opens))

theorem actual_native_union_Theta_square
    (s : Γ(∏ᶜ nativeUnionComponent I J M,⊤)) :
    nativeUnionSeamSectionsEquiv k I J M
        (nativeActualGroundSectionsMap k (nativeUnionDifferenceMap I J M) s) =
      nativeSelectedClosedLineDifference k I J M (nativeUnionMiddleSectionsEquiv k I J M s) := by
  funext i
  exact actual_native_union_difference_app I J M ⊤ s i

def actualNativeUnionThetaCokernelEquiv :
    (Γ(∏ᶜ nativeUnionSeam I J M,⊤) ⧸ LinearMap.range
      (nativeActualGroundSectionsMap k (nativeUnionDifferenceMap I J M))) ≃ₗ[k]
    ((∀ i, nativeClosedGlobalLine (I ⊔ J i) M) ⧸
      LinearMap.range (nativeSelectedClosedLineDifference k I J M)) :=
  linearCokernelEquivAcrossUniverses
    (nativeActualGroundSectionsMap k (nativeUnionDifferenceMap I J M))
    (nativeSelectedClosedLineDifference k I J M)
    (nativeUnionMiddleSectionsEquiv k I J M) (nativeUnionSeamSectionsEquiv k I J M)
    (actual_native_union_Theta_square k I J M)

end
end BiranII.NativeFiniteSchematicUnionTheta
