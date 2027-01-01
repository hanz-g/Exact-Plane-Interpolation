import EPIPaperICommonSymmetricDirectionGlobal
import EPIPaperICommonSymmetricPullFrame

/-! Read the off-diagonal coefficient directly from the quotient line over the nonreduced mark -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

variable {D' M' : InvertibleSheaf X} {j' : D'.obj ⟶ V} {q' : V ⟶ M'.obj}
  {z' : j' ≫ q' = 0} {e : LineFrame D.obj U} {e' : LineFrame D'.obj U}
  {b c : Pair V U} {d : ℕ}


omit [V.IsQuasicoherent] in
theorem entry_on_line (t' : Adapted j' q' e' c)
    {w : LineFrame M'.obj U} (hw : q'.app U (c true) = w.section₀)
    (r : j' ≫ q' = 0) (x : (sectionsFunctor U).obj V) :
    q'.app U x = c.repr x true • w.section₀ := by
  have h : q'.app U (c false) = 0 := by
    rw [← t'.includes]
    change (j' ≫ q').app U _ = _
    rw [r]
    rfl
  let f := ((sectionsFunctor U).map q').hom
  change f x = _
  have h₀ : f (c false) = 0 := h
  have h₁ : f (c true) = w.section₀ := hw
  conv_lhs => rw [pair_split c x]
  rw [map_add,_root_.map_smul,_root_.map_smul,h₀,h₁,smul_zero,zero_add]
  rfl

omit [V.IsQuasicoherent] in
theorem mark_coefficient (I : X.IdealSheafData) (h : IsAffineOpen U)
    (w : LineFrame M.obj U) (r : Γ(X,U))
    (p : I.subschemeι.pullbackSections M.obj U (r • w.section₀) = 0) :
    r ∈ I.ideal ⟨U,h⟩ := by
  rw [map_smulₛₗ] at p
  have u : (I.subschemeι.app U).hom r = 0 :=
    (w.onPreimage I.subschemeι).at_self.injective (p.trans (zero_smul _ _).symm)
  have k := I.subschemeι.ker_apply ⟨U,h⟩
  rw [Scheme.IdealSheafData.ker_subschemeι] at k
  rw [k]
  exact u

omit [V.IsQuasicoherent] in
theorem direction_entry (t : Adapted j q e b) (t' : Adapted j' q' e' c)
    (r : j' ≫ q' = 0) (h : IsAffineOpen U) (I : X.IdealSheafData)
    (p : (pullback (I^d).subschemeι).map (j ≫ q') = 0) :
    c.repr (b false) true ∈ (I.ideal ⟨U,h⟩)^d := by
  obtain ⟨w,hw⟩ := t'.projects
  suffices g : c.repr (b false) true ∈ (I^d).ideal ⟨U,h⟩ by
    rw [Scheme.IdealSheafData.ideal_pow] at g
    exact g
  apply mark_coefficient (I^d) h w
  rw [← entry_on_line t' hw r,← t.includes]
  let g := (I^d).subschemeι
  have y := g.pullbackSections_naturality D.obj U (j ≫ q') e.section₀
  rw [p] at y
  exact y.symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
