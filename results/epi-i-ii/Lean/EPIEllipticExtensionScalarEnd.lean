import EPIEllipticExtensionUnique

/-! A one-dimensional space of global functions forces any nonzero endomorphism of the unit to be invertible. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
    (s : unitLine X ≅ F.functor.obj B)


theorem unit_iso (b : Module.finrank K (Cohomology (unitLine X) 0) = 1)
    (f : unitLine X ⟶ unitLine X) (n : f ≠ 0) : IsIso f := by
  let F : X.Modules ≌ X.Modules := CategoryTheory.Equivalence.refl
  let t : unitLine X ≅ F.functor.obj (unitLine X) := Iso.refl _
  have a : read (F:=F) t (0 : unitLine X ⟶ unitLine X) = 0 := by
    simpa only [sub_self] using read_sub (F:=F) t f f
  have h : read (F:=F) t f ≠ 0 :=
    fun q => n ((read_bijective (F:=F) t).1 (q.trans a.symm))
  have z : generator (F:=F) t ≠ 0 := by
    intro q
    exact h (by rw [read,q,map_zero])
  obtain ⟨x,l⟩ := exists_smul_eq_of_finrank_eq_one b z (read (F:=F) t f)
  have u : x ≠ 0 := fun p => h (l.symm.trans (by rw [p,zero_smul]))
  obtain ⟨e,w⟩ := quotient_scale (F:=F) t u
  have m : f = e.hom := (read_bijective (F:=F) t).1 (l.symm.trans w.symm)
  rw [m]
  infer_instance

end
end EPI.ExtRow
