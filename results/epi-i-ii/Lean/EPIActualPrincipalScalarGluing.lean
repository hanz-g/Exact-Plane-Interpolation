import EPINativeSectionNaturality
import EPIActualOpenModuleFrameAmbientBasis
import EPIActualNativeNamedDualTensorIso
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Global division by a genuine global scalar on an actual framed line
sheaf. This is a sheaf-gluing argument, not a base-change theorem or an
assumption that global sections of a quotient are a quotient of sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry

namespace EPI.ActualPrincipalSpecialization
universe u
variable {X : Scheme.{u}}

theorem native_scalar_app_eq_smul (M : X.Modules) (r : Γ(X,⊤)) (U : X.Opens) (s : Γ(M,U)) :
    (M.globalSectionsSmul r).app U s = X.presheaf.map U.leTop.op r • s := by
  rw [globalSectionsSmul_app]
  exact M.smul_apply (X.presheaf.map U.leTop.op r) s

theorem restrict_native_scalar (M : X.Modules) (r : Γ(X,⊤))
    {V U : X.Opens} (i : V ⟶ U) (s : Γ(M,U)) :
    (M.globalSectionsSmul r).app V (M.presheaf.map i.op s) =
      M.presheaf.map i.op ((M.globalSectionsSmul r).app U s) :=
  ConcreteCategory.congr_hom ((M.globalSectionsSmul r).mapPresheaf.naturality i.op) s

/-- A scalar regular on the genuine affine open basis is injective on
sections of the same locally rank-one module over every open. -/
theorem native_scalar_app_injective (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (r : Γ(X,⊤)) (hReg : ∀ U : X.affineOpens, IsRegular (X.presheaf.map U.val.leTop.op r))
    (U : X.Opens) : Function.Injective ((M.globalSectionsSmul r).app U) := by
  classical
  intro s t hst
  have hNeighbour (x : U) : ∃ V : X.Opens, ∃ hVU : V ≤ U, x.val ∈ V ∧
      M.presheaf.map (homOfLE hVU).op s = M.presheaf.map (homOfLE hVU).op t := by
    obtain ⟨W,hWU,hxW,⟨e⟩⟩ := hM U x.val x.property
    obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset hxW
    let h : V ≤ U := hVW.trans hWU
    let i : V ⟶ U := homOfLE h
    refine ⟨V,h,hxV,?_⟩
    obtain ⟨b,hb⟩ := exists_ambient_basis_of_open_frame M W e V hVW
    obtain ⟨x₁,h₁⟩ := hb.surjective (M.presheaf.map i.op s)
    obtain ⟨x₂,h₂⟩ := hb.surjective (M.presheaf.map i.op t)
    let c : Γ(X,V) := X.presheaf.map V.leTop.op r
    have hMul : (M.globalSectionsSmul r).app V (M.presheaf.map i.op s) =
        (M.globalSectionsSmul r).app V (M.presheaf.map i.op t) :=
      (restrict_native_scalar M r i s).trans
        ((congrArg (M.presheaf.map i.op).hom hst).trans (restrict_native_scalar M r i t).symm)
    have hbase (q : Γ(X,V)) : (M.globalSectionsSmul r).app V (q • b) = (c * q) • b :=
      (native_scalar_app_eq_smul M r V (q • b)).trans (mul_smul c q b).symm
    have hMul' : (c * x₁) • b = (c * x₂) • b :=
      (hbase x₁).symm.trans
        ((congrArg ((M.globalSectionsSmul r).app V).hom h₁).trans
          (hMul.trans ((congrArg ((M.globalSectionsSmul r).app V).hom h₂).symm.trans (hbase x₂))))
    have hxy := (hReg ⟨V,hV⟩).left (hb.injective hMul')
    exact h₁.symm.trans ((congrArg (fun q : Γ(X,V) => q • b) hxy).trans h₂)
  choose V hVU hxV he using hNeighbour
  let i (x : U) : V x ⟶ U := homOfLE (hVU x)
  have hCov : U ≤ ⨆ x : U, V x := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  exact F.eq_of_locally_eq' V U i hCov s t he

/-- Local divisions by a regular scalar agree on overlaps and glue to
a division of the original section on the original open. -/
theorem exists_native_scalar_preimage_of_local (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (r : Γ(X,⊤)) (hReg : ∀ V : X.affineOpens, IsRegular (X.presheaf.map V.val.leTop.op r))
    (U : X.Opens) (s : Γ(M,U))
    (hloc : ∀ x : U, ∃ (V : X.Opens) (i : V ⟶ U), x.val ∈ V ∧
      ∃ t : Γ(M,V), (M.globalSectionsSmul r).app V t = M.presheaf.map i.op s) :
    ∃ t : Γ(M,U), (M.globalSectionsSmul r).app U t = s := by
  classical
  choose V i hxV t ht using hloc
  have hCov : U ≤ ⨆ x : U, V x := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  obtain ⟨b,hb,_⟩ : ∃! b : Γ(M,U), ∀ x : U, M.presheaf.map (i x).op b = t x :=
    F.existsUnique_gluing' V U i hCov t fun x y => by
      let W := V x ⊓ V y
      let j₁ : W ⟶ V x := homOfLE inf_le_left
      let j₂ : W ⟶ V y := homOfLE inf_le_right
      change M.presheaf.map j₁.op (t x) = M.presheaf.map j₂.op (t y)
      apply native_scalar_app_injective M hM r hReg W
      have h₁ := (restrict_native_scalar M r j₁ (t x)).trans
        ((congrArg (M.presheaf.map j₁.op).hom (ht x)).trans (EPI.NativeSectionNaturality.restrict_comp M j₁ (i x) s))
      have h₂ := (restrict_native_scalar M r j₂ (t y)).trans
        ((congrArg (M.presheaf.map j₂.op).hom (ht y)).trans (EPI.NativeSectionNaturality.restrict_comp M j₂ (i y) s))
      have hj : j₁ ≫ i x = j₂ ≫ i y := Subsingleton.elim _ _
      exact h₁.trans ((congrArg (fun k : W ⟶ U => M.presheaf.map k.op s) hj).trans h₂.symm)
  refine ⟨b,F.eq_of_locally_eq' V U i hCov _ _ (fun x => ?_)⟩
  exact (restrict_native_scalar M r (i x) b).symm.trans
    ((congrArg ((M.globalSectionsSmul r).app (V x)).hom (hb x)).trans (ht x))

end EPI.ActualPrincipalSpecialization
