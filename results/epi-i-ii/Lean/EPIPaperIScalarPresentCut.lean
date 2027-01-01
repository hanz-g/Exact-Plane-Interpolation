import EPIPaperIScalarIdealInComponents

/-! Use an explicit homogeneous equation as a map on the pulled ideal. On an uncut component retain its distinguished trivialization. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

open EPI.Elliptic.MarkedCubic
variable {T : Y.Modules} {S S' : Y.Opens}
    {u : T ⟶ 𝟙_ Y.Modules} {v : T ⟶ 𝟙_ Y.Modules}
    {L : LineFrame T S}
variable (l : (pullback q).obj M ≅ T) (d : (pullback q).obj N ≅ T)
    {x y : K}
variable {I I' : X.IdealSheafData}


def Presents (q : Y ⟶ X) (I : X.IdealSheafData) (u : T ⟶ 𝟙_ Y.Modules) : Prop :=
  ∃ l : (pullback q).obj I.sheaf ≅ T, l.hom ≫ u = asCut q I

theorem Presents.of_eq (c : I.IsEffectiveCartier)
    {A : Y.IdealSheafData} (e : I.comap q = A) (a : A.IsEffectiveCartier)
    (i : T ≅ A.sheaf) (g : i.hom ≫ A.sheafι = u) :
    Presents q I u := by
  subst A
  have : IsIso (I.pullbackSheafHom q) := isIso_pullbackSheafHom I q c a
  refine ⟨asIso (I.pullbackSheafHom q) ≪≫ i.symm,?_⟩
  rw [← g]
  simp [asCut]

theorem Presents.miss (c : I.IsEffectiveCartier) (e : I.comap q = ⊤) :
    Presents q I (𝟙 (𝟙_ Y.Modules)) := by
  refine Presents.of_eq c e (isEffectiveCartier_top _)
    (asIso (⊤ : Y.IdealSheafData).sheafι).symm ?_
  simp

theorem Presents.compare (e : Presents q I u) (e' : Presents q I' v)
    (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (k : ⊤ ≤ p ⁻¹ᵁ S)
    (z : Γ(T,S)) (hu : U ≤ I.support.compl) (hv : U ≤ I'.support.compl)
    (xz : observed p k u z = x) (yz : observed p k v z = y) (nx : x ≠ 0) :
    Along q p (e.choose ≪≫ e'.choose.symm) (outside_ideal hu) (outside_ideal hv) (y/x) :=
  Along.by_test _ _ h k z (cut_one _ e.choose_spec h hu)
    (cut_one _ e'.choose_spec h hv) xz yz nx

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
