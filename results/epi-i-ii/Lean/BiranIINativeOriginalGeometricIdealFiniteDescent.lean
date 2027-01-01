import BiranIINativeOriginalGeometricIdealBaseEquations
import BiranIINativeOriginalAlgebraicSectionCoefficients
import BiranIINativeOriginalTowerBaseIdealTransport

/-! Original Prop 2.1: descend the exact scheme-theoretic ideal of
the given closed subscheme over the algebraic field extension to
ONE finite intermediate field. The descended closed ideal lives on
the actual original base-change scheme; the comparison morphism is
the literal Cartesian field-change map and preserves the original
projection. No finite-type approximation or descent of ideal assumed. -/
namespace BiranII.NativeOriginalGeometricIdealFiniteDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators
noncomputable section
set_option autoImplicit false
universe u

theorem actual_native_original_geometric_ideal_finite_descent
    (F K : Type u) [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of F))] [X.IsProjectiveOver F]
    (I : (pullback (X ↘ Spec (CommRingCat.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))).IdealSheafData) :
    let r := X ↘ Spec (CommRingCat.of F)
    let aK := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let YK := pullback r aK
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      let aE := Spec.map (CommRingCat.ofHom (algebraMap F E))
      let aEK := Spec.map (CommRingCat.ofHom (algebraMap E K))
      let YE := pullback r aE
      ∃ (z : YK ⟶ YE) (J : YE.IdealSheafData),
        z ≫ pullback.fst r aE = pullback.fst r aK ∧
        IsPullback z (pullback.snd r aK) (pullback.snd r aE) aEK ∧
        J.comap z = I := by
  intro r aK YK
  let fK : YK ⟶ X := pullback.fst r aK
  let pK := pullback.snd r aK
  let _ : YK.Over (Spec (CommRingCat.of K)) := ⟨pK⟩
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of F)))
  obtain ⟨A,_,n,m,s,hNative⟩ :=
    BiranII.NativeOriginalGeometricIdealBaseEquations.actual_native_original_geometric_ideal_base_equations
      F K I
  let L := TauCeti.tensorPow A n
  obtain ⟨E,hFin,d,b,c,hCoeff⟩ :=
    BiranII.NativeOriginalAlgebraicSectionCoefficients.actual_native_original_algebraic_section_coefficients
      F K L m s
  let _ : FiniteDimensional F E := hFin
  let aE := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let aEK := Spec.map (CommRingCat.ofHom (algebraMap E K))
  let YE := pullback r aE
  let fE : YE ⟶ X := pullback.fst r aE
  let pE := pullback.snd r aE
  let _ : YE.Over (Spec (CommRingCat.of E)) := ⟨pE⟩
  let _ : IsProper pE := inferInstanceAs (IsProper (pullback.snd r aE))
  let _ : IsProper (YE ↘ Spec (CommRingCat.of E)) := inferInstanceAs (IsProper pE)
  let u : CommRingCat.of F ⟶ CommRingCat.of E :=
    CommRingCat.ofHom (algebraMap F E)
  let v : CommRingCat.of E ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap E K)
  let w : CommRingCat.of F ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap F K)
  have hRing : u ≫ v = w := by
    change CommRingCat.ofHom (algebraMap F E) ≫ CommRingCat.ofHom (algebraMap E K) =
      CommRingCat.ofHom (algebraMap F K)
    exact (CommRingCat.ofHom_comp (algebraMap F E) (algebraMap E K)).symm.trans
      (congrArg CommRingCat.ofHom (IsScalarTower.algebraMap_eq F E K).symm)
  have hBase : aEK ≫ aE = aK :=
    (Spec.map_comp u v).symm.trans (congrArg Spec.map hRing)
  have hCond : fK ≫ r = (pK ≫ aEK) ≫ aE := by
    calc
      _ = pK ≫ aK := pullback.condition
      _ = pK ≫ aEK ≫ aE := congrArg (fun z => pK ≫ z) hBase.symm
      _ = _ := (Category.assoc _ _ _).symm
  let z : YK ⟶ YE := pullback.lift fK (pK ≫ aEK) hCond
  have hz : z ≫ fE = fK := pullback.lift_fst _ _ _
  have hzE : z ≫ pE = pK ≫ aEK := pullback.lift_snd _ _ _
  have hOuter : IsPullback (z ≫ fE) pK r (aEK ≫ aE) := by
    rw [hz,hBase]
    exact IsPullback.of_hasPullback r aK
  have hPB : IsPullback z pK pE aEK :=
    hOuter.of_right hzE (IsPullback.of_hasPullback r aE)
  let L₁ := (InvertibleSheaf.pullback fE).obj L
  let L₂ := (InvertibleSheaf.pullback fK).obj L
  let t : Fin m → Γ(L₁.obj,⊤) := fun i =>
    ∑ j : Fin d, c i j • fE.pullbackSectionsLE L.obj ⊤ ⊤ fE.preimage_top.ge (b j)
  let q : Fin m → Γ(L₂.obj,⊤) := fun i =>
    ∑ j : Fin d, algebraMap E K (c i j) •
      fK.pullbackSectionsLE L.obj ⊤ ⊤ fK.preimage_top.ge (b j)
  let J : YE.IdealSheafData := L₁.baseIdeal t
  have hTransport : L₂.baseIdeal q = J.comap z :=
    BiranII.NativeOriginalTowerBaseIdealTransport.actual_native_original_tower_base_ideal_transport
      E K fE z fK hz hPB L d m b c
  have hCoeffEq : s = q := funext hCoeff
  have hJ : J.comap z = I := hTransport.symm.trans
    ((congrArg L₂.baseIdeal hCoeffEq.symm).trans hNative)
  exact ⟨E,hFin,z,J,hz,hPB,hJ⟩

end
end BiranII.NativeOriginalGeometricIdealFiniteDescent
