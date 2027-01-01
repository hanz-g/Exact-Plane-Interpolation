import EPIActualNativePullbackFrameAmbientSection

/-! Restriction of a true regular ideal module along any actual scheme
map keeps the chosen generator as a module frame. The pullback section
is the actual adjunction unit; this is not the zero image ideal along
the associated closed subscheme. -/
noncomputable section
namespace EPI.ActualNativePulledIdealGeneratorFrameBasis
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame EPI.ActualNativePullbackSections
open EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem frameHom_of_actual_section_injective {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    Function.Injective (frameHom M U) := by
  intro a b h
  let Q := M.restrict U.ι
  let j : (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ⟶ U := homOfLE (U.ι_image_le ⊤)
  have hj : j = eqToHom U.ι_image_top := Subsingleton.elim _ _
  let _ : IsIso j := by rw [hj]; infer_instance
  have hh : restrictedBasisSection M U a = restrictedBasisSection M U b :=
    Q.unitHomEquivTop.symm.injective h
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
    ((ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι ⊤).inv).injective hh)

theorem actual_native_generatorOpenIso_ambient_section_eq
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (g : Γ(X,U.val)) (hg : IsSMulRegular Γ(X,U.val) g)
    (hI : I.ideal U = Ideal.span (Set.singleton g)) :
    ambientCompatibleFrameSection I.sheaf U.val (generatorOpenIso I U g hg hI U.val le_rfl) =
      generatorSection I U g hI := by
  let E := generatorOpenIso I U g hg hI U.val le_rfl
  let s := generatorSection I U g hI
  let j : U.val ⟶ U.val := homOfLE le_rfl
  have hId : j = 𝟙 U.val := Subsingleton.elim _ _
  have hS : I.sheaf.presheaf.map j.op s = s := by
    rw [hId,op_id]
    exact ConcreteCategory.congr_hom (I.sheaf.presheaf.map_id (op U.val)) s
  apply frameHom_of_actual_section_injective I.sheaf U.val
  exact (ambientCompatibleFrameSection_hom I.sheaf U.val E).trans
    ((generatorOpenIso_hom I U g hg hI U.val le_rfl).trans
      (congrArg (frameHom I.sheaf U.val) hS))

theorem actual_native_pulled_ideal_generator_basis_on_each_subopen
    {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
    (U : X.affineOpens) (g : Γ(X,U.val)) (hg : IsSMulRegular Γ(X,U.val) g)
    (hI : I.ideal U = Ideal.span (Set.singleton g))
    (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U.val) :
    let M := (pullback f).obj I.sheaf
    Function.Bijective (fun r : Γ(Y,V) => r • M.presheaf.map (homOfLE hV).op
      (actualNativePullSection f I.sheaf U.val (generatorSection I U g hI))) := by
  let M := (pullback f).obj I.sheaf
  let W := f ⁻¹ᵁ U.val
  let e := generatorOpenIso I U g hg hI U.val le_rfl
  let b := pullbackOpenFrame f U.val I.sheaf e
  have he : ambientCompatibleFrameSection M W b =
      actualNativePullSection f I.sheaf U.val (generatorSection I U g hI) :=
    (EPI.ActualNativePulledFrameUnit.actual_pullback_open_frame_ambient_section f U.val I.sheaf e).trans
      (congrArg (actualNativePullSection f I.sheaf U.val) (actual_native_generatorOpenIso_ambient_section_eq I U g hg hI))
  have hb := ambientCompatibleFrameSection_bijective M W b V hV
  rw [he] at hb
  exact hb

end EPI.ActualNativePulledIdealGeneratorFrameBasis
