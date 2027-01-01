import EPIPaperICommonSymmetricCover
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-! The saturated distinguished line appearing when the moving section has
a simple zero at Q need not be the unit. The exact native short sequence
has genuine local rank-two frames, so its actual twisted symmetric power
is finite locally free. This is used for the spatial Q restriction kernel. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
universe u
variable {X : Scheme.{u}} {V : X.Modules}
variable {D M : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj}
variable {z : j ≫ q = 0}

theorem actual_saturated_symmetric_twist_finiteLocallyFree
    (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X) (m : ℕ) :
    Scheme.Modules.isFiniteLocallyFree X (symPow V m ⊗ L.obj) := by
  let _ : V.IsQuasicoherent :=
    (isQuasicoherent X).prop_X₂_of_shortExact a inferInstance inferInstance
  let S := {U : X.Opens // IsAffineOpen U ∧
    Nonempty (Pair V U) ∧ Nonempty (LineFrame L.obj U)}
  have cov : (⨆ i : S, i.val) = ⊤ := by
    refine top_unique fun x _ => Opens.mem_iSup.mpr ?_
    obtain ⟨C,hC,⟨e⟩⟩ := line_around D x
    obtain ⟨O,_,hx,le,⟨w⟩⟩ := line_affine M hC
    obtain ⟨U,hU,hx',le',⟨l⟩⟩ := line_affine L hx
    obtain ⟨b,_⟩ := adapted_exists a hU
      (e.restrict (homOfLE (le'.trans le))) (w.restrict (homOfLE le'))
    exact ⟨⟨U,hU,⟨b⟩,⟨l⟩⟩,hx'⟩
  apply Scheme.Modules.isFiniteLocallyFree_of_finite_projective_sections
    (symPow V m ⊗ L.obj) (fun i : S => i.val) (fun i => i.property.1) cov
  intro i
  let b := i.property.2.1.some
  let l := i.property.2.2.some
  let e := localForm i.property.1 b l m
  let _ := Module.Free.of_basis ((Pi.basisFun Γ(X,i.val) (Fin (m+1))).map e)
  exact ⟨Module.Finite.equiv e,inferInstance⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
