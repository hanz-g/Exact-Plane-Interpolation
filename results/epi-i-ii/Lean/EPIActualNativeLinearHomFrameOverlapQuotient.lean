import EPIActualNativeLinearHomFrameNaturalSection

/-! Native frame of linear Hom is the target frame divided by the
source frame on the very same overlap. No fractions of arbitrary
coordinates: both transition scalars are genuine native units. -/
noncomputable section
namespace EPI.ActualOpenDualFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

private theorem two_local_frames_Hom_scale {Y : Scheme.{u}} {A B : Y.Modules}
    (a₀ a₁ : O Y ≅ A) (b₀ b₁ : O Y ≅ B) (u v : (Γ(Y,⊤))ˣ)
    (ha : a₁.hom = (O Y).globalSectionsSmul (↑u : Γ(Y,⊤)) ≫ a₀.hom)
    (hb : b₁.hom = (O Y).globalSectionsSmul (↑v : Γ(Y,⊤)) ≫ b₀.hom) :
    a₁.inv ≫ b₁.hom =
      (a₀.inv ≫ b₀.hom) ≫ B.globalSectionsSmul (↑(u⁻¹*v) : Γ(Y,⊤)) := by
  let R := Γ(Y,⊤)
  have hu : (↑(u⁻¹) : R) * (↑u : R) = 1 := by
    rw [mul_comm (↑(u⁻¹) : R) (↑u : R), ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc : (O Y).globalSectionsSmul (↑u : R) ≫
      (O Y).globalSectionsSmul (↑(u⁻¹) : R) = 𝟙 (O Y) := by
    rw [← globalSectionsSmul_mul, hu, globalSectionsSmul_one]
  have hx : a₁.hom ≫ (a₀.inv ≫ (O Y).globalSectionsSmul (↑(u⁻¹) : R)) = 𝟙 (O Y) := by
    rw [ha]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hc
  have hinv : a₁.inv = a₀.inv ≫ (O Y).globalSectionsSmul (↑(u⁻¹) : R) :=
    (cancel_epi a₁.hom).mp (a₁.hom_inv_id.trans hx.symm)
  calc
    _ = (a₀.inv ≫ (O Y).globalSectionsSmul (↑(u⁻¹) : R)) ≫
        ((O Y).globalSectionsSmul (↑v : R) ≫ b₀.hom) := by rw [hinv,hb]
    _ = a₀.inv ≫ ((O Y).globalSectionsSmul (↑(u⁻¹) : R) ≫
        (O Y).globalSectionsSmul (↑v : R)) ≫ b₀.hom := by simp only [Category.assoc]
    _ = a₀.inv ≫ (O Y).globalSectionsSmul (↑(u⁻¹*v) : R) ≫ b₀.hom := by
      rw [← globalSectionsSmul_mul, ← Units.val_mul, mul_comm v (u⁻¹)]
    _ = _ :=
      (congrArg (fun k => a₀.inv ≫ k)
        (globalSectionsSmul_naturality b₀.hom (↑(u⁻¹*v) : R))).trans
        (Category.assoc _ _ _).symm

theorem native_linearHom_ambient_frame_transition_quotient {X : Scheme.{u}} (A B : X.Modules)
    {U U₀ U₁ : X.Opens} (j₀ : U ⟶ U₀) (j₁ : U ⟶ U₁)
    (a₀ : O U₀.toScheme ≅ A.restrict U₀.ι) (a₁ : O U₁.toScheme ≅ A.restrict U₁.ι)
    (b₀ : O U₀.toScheme ≅ B.restrict U₀.ι) (b₁ : O U₁.toScheme ≅ B.restrict U₁.ι)
    (u v : (Γ(U.toScheme,⊤))ˣ)
    (ha : (restrictNativeFrame A j₁ a₁).hom =
      (O U.toScheme).globalSectionsSmul (↑u : Γ(U.toScheme,⊤)) ≫ (restrictNativeFrame A j₀ a₀).hom)
    (hb : (restrictNativeFrame B j₁ b₁).hom =
      (O U.toScheme).globalSectionsSmul (↑v : Γ(U.toScheme,⊤)) ≫ (restrictNativeFrame B j₀ b₀).hom) :
    (nativeLinearHomModuleSheaf A B).presheaf.map j₁.op (nativeLinearHomFrameSection A B U₁ a₁ b₁) =
      U.topIso.hom (↑(u⁻¹*v) : Γ(U.toScheme,⊤)) •
        (nativeLinearHomModuleSheaf A B).presheaf.map j₀.op
          (nativeLinearHomFrameSection A B U₀ a₀ b₀) := by
  rw [native_linearHom_frame_section_restrict, native_linearHom_frame_section_restrict]
  let A₀ := restrictNativeFrame A j₀ a₀
  let A₁ := restrictNativeFrame A j₁ a₁
  let B₀ := restrictNativeFrame B j₀ b₀
  let B₁ := restrictNativeFrame B j₁ b₁
  change A₁.inv ≫ B₁.hom = (A₀.inv ≫ B₀.hom) ≫ (B.restrict U.ι).globalSectionsSmul
    (U.topIso.inv (U.topIso.hom (↑(u⁻¹*v) : Γ(U.toScheme,⊤))))
  rw [U.topIso.hom_inv_id_apply]
  exact two_local_frames_Hom_scale A₀ A₁ B₀ B₁ u v ha hb

end EPI.ActualOpenDualFrame
