import EPIActualModulePointwiseLift
import EPIActualPrincipalClosedFibreKernel

/-! The actual principal-fibre kernel on native morphisms of modules.
Unlike the earlier unit-to-line theorem, the domain here is an arbitrary
actual module; its sections are divided and glued functorially. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits (comp_zero)
open AlgebraicGeometry.Scheme.Modules EPI.ActualClosedBoundary EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPI.ActualPrincipalSpecialization
universe u
variable {X Z : Scheme.{u}}

/-- A native morphism which vanishes on the genuine scalar-cut closed
fibre factors through multiplication by the scalar on its same target. -/
theorem actual_pullback_native_hom_zero_factor
    (i : Z ⟶ X) [IsClosedImmersion i] {A B : X.Modules}
    (hB : HasNativeCofinalFrames B) (r : Γ(X,⊤))
    (hReg : ∀ U : X.affineOpens, IsRegular (X.presheaf.map U.val.leTop.op r))
    (hPri : ∀ U : X.affineOpens,
      i.ker.ideal U = Ideal.span (Set.singleton (X.presheaf.map U.val.leTop.op r)))
    (f : A ⟶ B) (hf : (pullback i).map f = 0) :
    ∃ d : A ⟶ B, d ≫ B.globalSectionsSmul r = f := by
  refine EPI.ActualModulePointwiseLift.exists_native_factor_of_every_open f
    (B.globalSectionsSmul r) (native_scalar_app_injective B hB r hReg) ?_
  intro U s
  refine exists_native_scalar_preimage_of_local B hB r hReg U (f.app U s) ?_
  intro x
  obtain ⟨W,hWU,hxW,⟨e⟩⟩ := hB U x.val x.property
  obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset hxW
  let Vₐ : X.affineOpens := ⟨V,hV⟩
  let eV := restrictNativeFrame B (homOfLE hVW) e
  let j : V ⟶ U := homOfLE (hVW.trans hWU)
  let ss : Γ(A,V) := A.presheaf.map j.op s
  obtain ⟨c,hc,z,hcz⟩ := pulled_zero_value_mem_actual_ker_product i f hf V eV ss
  have hca : c ∈ i.ker.ideal Vₐ := (i.ker.sections_eq_ideal Vₐ) ▸ hc
  rw [hPri Vₐ] at hca
  let rv : Γ(X,V) := X.presheaf.map V.leTop.op r
  obtain ⟨q,hq⟩ : rv ∣ c := Ideal.mem_span_singleton.mp hca
  have hNat : f.app V ss = B.presheaf.map j.op (f.app U s) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) s
  refine ⟨V,j,hxV,q • z,?_⟩
  exact (native_scalar_app_eq_smul B r V (q • z)).trans
    ((mul_smul rv q z).symm.trans
      ((congrArg (fun d : Γ(X,V) => d • z) hq.symm).trans (hcz.trans hNat)))

/-- Converse: if the same global scalar dies on the actual fibre,
every such native multiple has zero pullback. -/
theorem actual_pullback_native_hom_zero_of_factor
    (i : Z ⟶ X) {A B : X.Modules} (r : Γ(X,⊤)) (hr : i.appTop r = 0)
    (f : A ⟶ B) (h : ∃ d : A ⟶ B, d ≫ B.globalSectionsSmul r = f) :
    (pullback i).map f = 0 := by
  obtain ⟨d,hd⟩ := h
  let F := pullback i
  let m := B.globalSectionsSmul r
  have hm : F.map m = 0 :=
    (pullback_map_globalSectionsSmul i B r).trans
      ((congrArg (fun z : Γ(Z,⊤) => (F.obj B).globalSectionsSmul z) hr).trans
        (globalSectionsSmul_zero (F.obj B)))
  exact (congrArg (fun z : A ⟶ B => F.map z) hd.symm).trans
    ((F.map_comp d m).trans ((congrArg (fun z => F.map d ≫ z) hm).trans
      (comp_zero (f := F.map d))))

end EPI.ActualPrincipalSpecialization
