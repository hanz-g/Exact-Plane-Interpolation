import EPIPaperIScalarPresentCut

/-! For two Cartier points disjoint from the bridge only the two readings on the old component are needed. -/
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


theorem avoids_cut (e : I.comap q = ⊤) : ⊤ ≤ q ⁻¹ᵁ I.support.compl := by
  have t := congrArg Scheme.IdealSheafData.support e
  rw [support_comap,support_top] at t
  intro x _
  exact fun hx => (show x ∉ (⊥ : TopologicalSpace.Closeds Y)
    from Set.notMem_empty x) ((SetLike.ext_iff.mp t x).mp hx)

theorem TwoEnds.cuts (c : I.IsEffectiveCartier) (d : I'.IsEffectiveCartier)
    (ri : I.comap D.right = ⊤) (rj : I'.comap D.right = ⊤)
    (l : Presents D.left I u) (m : Presents D.left I' v)
    (pair : ∀ i, ∃ (S : Y.Opens) (k : ⊤ ≤ (D.first i) ⁻¹ᵁ S) (w : Γ(T,S)),
      observed (D.first i) k u w = a i ∧ observed (D.first i) k v w = b i)
    (nz : ∀ i, a i ≠ 0) :
    D.Transport (LineBundleClass.mk c.toInvertibleSheaf / LineBundleClass.mk d.toInvertibleSheaf)
      (b/a) 1 := by
  let U := I.support.compl ⊓ I'.support.compl
  have h : ⊤ ≤ D.right ⁻¹ᵁ U := le_inf (avoids_cut ri) (avoids_cut rj)
  have r := Presents.miss c ri
  have s := Presents.miss d rj
  refine ⟨c.toInvertibleSheaf,d.toInvertibleSheaf,rfl,?_⟩
  rw [c.toInvertibleSheaf_obj,d.toInvertibleSheaf_obj]
  refine ⟨l.choose ≪≫ m.choose.symm,r.choose ≪≫ s.choose.symm,fun i =>
    ⟨U,outside_ideal inf_le_left,outside_ideal inf_le_right,?_,?_⟩⟩
  · have z : ⊤ ≤ (D.first i ≫ D.left) ⁻¹ᵁ U := by
      rw [D.meet,Scheme.Hom.comp_preimage,top_unique h,Scheme.Hom.preimage_top]
    obtain ⟨S,k,w,f,g⟩ := pair i
    exact l.compare m z k w inf_le_left inf_le_right f g (nz i)
  · have z : ⊤ ≤ (D.second i) ⁻¹ᵁ (D.right ⁻¹ᵁ U) := by
      rw [top_unique h, Scheme.Hom.preimage_top]
    let k := (D.second i).preimage_top.ge
    have w : observed (D.second i) k (𝟙 (𝟙_ Z.Modules)) (unitFrame ⊤).section₀ = 1 :=
      map_one (evalTrait (D.second i) k)
    simpa only [div_one,Pi.one_apply] using
      r.compare s z k _ inf_le_left inf_le_right w w one_ne_zero

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
