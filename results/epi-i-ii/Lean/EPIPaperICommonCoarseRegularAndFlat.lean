import EPIPaperICommonCoarseCoherentHom
import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible

/-! I, §7.5. Scalar regularity on the coarse model and the line classes after a flat pullback. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Injective scalars stay injective on the actual Hom sheaves and horizontal products. -/
open CategoryTheory.Limits

/-- An injective scalar on the structure sheaf stays injective. In
particular this applies to a parameter of a flat one-dimensional base. -/
def Regular (M : X.Modules) : Prop :=
  ∀ c : Γ(X,⊤), Mono ((𝟙_ X.Modules).globalSectionsSmul c) → Mono (M.globalSectionsSmul c)

theorem regular_unit (X : Scheme.{u}) : Regular (𝟙_ X.Modules) := fun _ r => r

theorem Regular.subsheaf (a : Regular N) (i : M ⟶ N) [Mono i] : Regular M := by
  intro c m
  have := a c m
  have : Mono (M.globalSectionsSmul c ≫ i) := by
    rw [globalSectionsSmul_naturality]
    infer_instance
  exact mono_of_mono (M.globalSectionsSmul c) i

theorem regular_ideal (I : X.IdealSheafData) : Regular I.sheaf :=
  (regular_unit X).subsheaf I.sheafι

theorem Regular.hom (b : Regular N) (M : X.Modules) : Regular (homSheaf M N) := by
  intro c r
  have := b c r
  rw [homSheaf,← ihom_map_globalSectionsSmul]
  infer_instance

theorem regular_dual (M : X.Modules) : Regular (dualOf M) :=
  (regular_unit X).hom M

theorem Regular.prod (b : Regular N) (M : X.Modules) : Regular (product M N) :=
  b.hom (dualOf M)

theorem regular_line (L : InvertibleSheaf X) : Regular L.obj := by
  obtain ⟨e⟩ := productLine (N:=𝟙_ X.Modules) L
  exact ((regular_unit X).prod L.obj).subsheaf (e ≪≫ ρ_ _).inv
end

section
/-! I, §7.5. Actual invertible sheaf classes of the horizontal ideals and products under flat pullback. -/
open LineBundleClass
variable (p : Y ⟶ X) {A B : LineBundleClass Y}

/-- The sheaf on the total space induces the specified invertible sheaf
class after base change. Retain an actual isomorphism, up to existence. -/
def Along (M : X.Modules) (A : LineBundleClass Y) : Prop :=
  ∃ L : InvertibleSheaf Y, Nonempty ((Scheme.Modules.pullback p).obj M ≅ L.obj) ∧ mk L = A

theorem along_line (L : InvertibleSheaf X) :
    Along p L.obj (LineBundleClass.pullback p (mk L)) :=
  ⟨(InvertibleSheaf.pullback p).obj L, ⟨Iso.refl _⟩, (pullback_mk p L).symm⟩

theorem along_unit : Along p (𝟙_ X.Modules) 1 :=
  ⟨InvertibleSheaf.trivial Y, ⟨(Functor.Monoidal.εIso (Scheme.Modules.pullback p)).symm ≪≫
    (InvertibleSheaf.trivialObjIsoUnit Y).symm⟩,
    mk_trivial⟩

theorem along_ideal [Flat p] {I : X.IdealSheafData} (e : (I.comap p).IsEffectiveCartier) :
    Along p I.sheaf (mk e.toInvertibleSheaf) :=
  ⟨e.toInvertibleSheaf,⟨@asIso _ _ _ _ (I.pullbackSheafHom p) (I.isIso_pullbackSheafHom_of_flat p)⟩,rfl⟩

variable {p}

theorem Along.iso (a : Along p M A) {L : InvertibleSheaf Y} (e : mk L = A) :
    Nonempty ((Scheme.Modules.pullback p).obj M ≅ L.obj) := by
  obtain ⟨D,⟨t⟩,v⟩ := a
  exact ⟨t ≪≫ (mk_eq_mk_iff.mp (v.trans e.symm)).some⟩

theorem Along.hom [Flat p] [M.IsFinitePresentation] (a : Along p M A) (b : Along p N B) :
    Along p (homSheaf M N) (A⁻¹*B) := by
  obtain ⟨L,⟨e⟩,rfl⟩ := a
  obtain ⟨D,⟨f⟩,rfl⟩ := b
  exact ⟨L.dual.tensorProduct D,⟨homPullback M N p ≪≫ homIso e f ≪≫ homLine L ≪≫
    (InvertibleSheaf.tensorProductObjIso L.dual D).symm⟩,rfl⟩

theorem Along.dual [Flat p] [M.IsFinitePresentation] (a : Along p M A) :
    Along p (dualOf M) A⁻¹ := by
  simpa only [dualOf,mul_one] using a.hom (along_unit p)

theorem Along.prod [Flat p] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (a : Along p M A) (b : Along p N B) : Along p (product M N) (A*B) := by
  have := finite_dual M
  simpa only [product,inv_inv] using a.dual.hom b
end

end
end EPI.FastChain.Coarse
