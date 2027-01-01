import EPIPaperIScalarFunctionalRatio

/-! The ratio along a component can be computed on any common local section on which the denominator is nonzero. -/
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

theorem Along.by_test (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (k : ⊤ ≤ p ⁻¹ᵁ S)
    (z : Γ(T,S))
    (fl : observed p h u ((f.onPreimage q).via l).section₀ = 1)
    (gd : observed p h v ((g.onPreimage q).via d).section₀ = 1)
    (xz : observed p k u z = x) (yz : observed p k v z = y) (nx : x ≠ 0) :
    Along q p (l ≪≫ d.symm) f g (y/x) := by
  let m := (f.onPreimage q).via l
  let n := (g.onPreimage q).via d
  obtain ⟨c,e⟩ := n.at_self.2 m.section₀
  refine ⟨h,c,?_,?_⟩
  · apply mono_section d.hom
    rw [d.hom.app_smul]
    have u : (l ≪≫ d.symm).hom ≫ d.hom = l.hom := by simp
    change ((l ≪≫ d.symm).hom ≫ d.hom).app (q ⁻¹ᵁ U) (q.pullbackSections M U f.section₀) = c • n.section₀
    rw [u]
    exact e.symm
  · have t := observed.cross h k u v m z
    change observed p h u m.section₀ = 1 at fl
    change observed p h v n.section₀ = 1 at gd
    rw [xz,yz,fl,← e,observed.smul,gd,mul_one,one_mul] at t
    exact (eq_div_iff nx).mpr t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
