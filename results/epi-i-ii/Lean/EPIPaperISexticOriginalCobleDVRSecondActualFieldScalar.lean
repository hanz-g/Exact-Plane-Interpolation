import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalCentralFibre

/-! Original second family, actual full central scheme, and actual W
carry compatible copies of K on their genuine structure rings. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev r := originalCobleDVRSecondCentralToOld K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev oldC := originalCobleDVROldCoefficientProjection K
private abbrev P := originalCobleDVRSecondGlobalProjection K v ≫ originalCobleDVRFirstCoefficientProjection K v
private abbrev KSpec := Spec (CommRingCat.of K)
private abbrev ρ := CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K)
private abbrev C := CommRingCat.ofHom (PowerSeries.C : K →+* PowerSeries K)

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_coeff_constant_section :
    Spec.map (ρ K) ≫ Spec.map (C K) = 𝟙 (KSpec K) := by
  have h : C K ≫ ρ K = 𝟙 (CommRingCat.of K) := by
    ext x
    exact PowerSeries.constantCoeff_C x
  rw [← Spec.map_comp,h,Spec.map_id]

def originalCobleSecondFamilyToK :
    OriginalCobleDVRSecondGlobalRees K v ⟶ KSpec K := P K v ≫ Spec.map (C K)

def originalCobleSecondCentralToK :
    OriginalCobleDVRSecondCentralFibre K v ⟶ KSpec K := r K v ≫ oldC K

def originalCobleSecondWToK :
    OriginalCobleDVRSecondGlobalExceptionalOverGamma K v ⟶ KSpec K :=
  w K v ≫ originalCobleSecondCentralToK K v

theorem originalCobleSecondCentralToGlobal_over_K :
    i K v ≫ originalCobleSecondFamilyToK K v = originalCobleSecondCentralToK K v := by
  have h := (originalCobleDVRSecondCentralCoefficient_cartesian K v).w
  change i K v ≫ (P K v ≫ Spec.map (C K)) = r K v ≫ oldC K
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ Spec.map (C K)) h).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => (r K v ≫ oldC K) ≫ f) (actual_coeff_constant_section K)).trans
          (Category.comp_id _))))

abbrev originalActualGlobalFieldScalar {Y : Scheme.{u}} (g : Y ⟶ KSpec K) : K →+* Γ(Y,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom

omit [CharZero K] [IsAlgClosed K] in
private theorem actual_field_scalar_pullback {Y Z : Scheme.{u}}
    (f : Y ⟶ Z) (g : Z ⟶ KSpec K) (h : Y ⟶ KSpec K) (hh : f ≫ g = h) :
    f.appTop.hom.comp (originalActualGlobalFieldScalar K g) =
      originalActualGlobalFieldScalar K h := by
  apply RingHom.ext
  intro a
  have hn : g.appTop ≫ f.appTop = h.appTop :=
    (Scheme.Hom.comp_appTop f g).symm.trans (congrArg Scheme.Hom.appTop hh)
  exact ConcreteCategory.congr_hom hn ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)

theorem originalCobleSecondCentral_field_scalar :
    (i K v).appTop.hom.comp (originalActualGlobalFieldScalar K (originalCobleSecondFamilyToK K v)) =
      originalActualGlobalFieldScalar K (originalCobleSecondCentralToK K v) :=
  actual_field_scalar_pullback K (i K v) _ _ (originalCobleSecondCentralToGlobal_over_K K v)

theorem originalCobleSecondW_field_scalar :
    (w K v).appTop.hom.comp (originalActualGlobalFieldScalar K (originalCobleSecondCentralToK K v)) =
      originalActualGlobalFieldScalar K (originalCobleSecondWToK K v) :=
  actual_field_scalar_pullback K (w K v) _ _ rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
