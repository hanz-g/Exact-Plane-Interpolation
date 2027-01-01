import EPIPaperICommonLiftRingChart

/-! Off the exceptional support the twist has the canonical factor one, including non-affine neighborhoods. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis
open Hartogs BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {I : X.IdealSheafData} {U V : X.Opens}


def outside_ideal (h : U ≤ I.support.compl) : LineFrame I.sheaf U where
  section₀ := I.sectionMk 1 ((I.one_mem_sections_iff_le_support_compl U).mpr h)
  frame V i := by
    let s := I.sectionMk 1 ((I.one_mem_sections_iff_le_support_compl U).mpr h)
    have t (r : Γ(X,V)) : I.sheafι.app V (r • I.sheaf.presheaf.map i.op s) = r := by
      rw [I.sheafι.app_smul,I.sheafι_app_map]
      change r * X.presheaf.map i.op 1 = r
      rw [map_one,mul_one]
    exact ⟨fun r q k => (t r).symm.trans
      ((congrArg (I.sheafι.app V) k).trans (t q)),fun y => ⟨I.sheafι.app V y,
        I.sheafι_app_injective V (t _)⟩⟩

theorem off_support (h : U ≤ I.support.compl) (e : LineFrame M U) :
    ∃ b : LineFrame (M ⊗ I.sheaf) U, (includeIdeal M I).app U b.section₀ = e.section₀ :=
  ⟨together e (outside_ideal h),(included e (outside_ideal h)).trans (one_smul Γ(X,U) _)⟩

theorem mono_include (L : InvertibleSheaf X) (I : X.IdealSheafData) :
    Mono (includeIdeal L.obj I) := by
  have : Mono (L.obj ◁ I.sheafι) := (I.shortExact_tensor_toPushforwardSubscheme L.obj).mono_f
  unfold includeIdeal
  infer_instance

theorem mono_section (f : M ⟶ N) [Mono f] (U : X.Opens) : Function.Injective (f.app U) :=
  (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor U).map_mono f)

end
end EPI.Incidence.Coble.TwoWeights.Lift
