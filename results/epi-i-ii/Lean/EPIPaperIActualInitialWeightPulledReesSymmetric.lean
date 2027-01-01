import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
import EPINativeIdealProductLayerPullback

/-! The canonical symmetric algebra map for the pulled Rees algebra of an
actual ideal sheaf, on the same specified closed immersion. Its degree
components and pure ambient products use the original ideal powers and
the original cokernel maps. Neither local freeness nor regularity is
presumed; those are needed later to show these maps are isomorphisms. -/
namespace EPIPaperI.ActualInitialWeightRees
open AlgebraicGeometry CategoryTheory Limits DirectSum
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open EPI.NativeIdealProductLayerPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

/-- Type the evaluations once in scheme modules, before specializing
the source and target to the symmetric-power sheaves. -/
private theorem nativeAppComp {Y : Scheme.{u}} {M N P : Y.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (U : Y.Opens) (a : Γ(M,U)) :
    (f ≫ g).app U a = g.app U (f.app U a) := rfl

private theorem nativeAppId {Y : Scheme.{u}} {M : Y.Modules}
    (U : Y.Opens) (a : Γ(M,U)) : (𝟙 M : M ⟶ M).app U a = a := rfl

private theorem nativeAppIsoHomInv {Y : Scheme.{u}} {M N : Y.Modules}
    (e : M ≅ N) (U : Y.Opens) (a : Γ(M,U)) :
    e.inv.app U (e.hom.app U a) = a :=
  (nativeAppComp e.hom e.inv U a).symm.trans
    ((congrArg (fun f : M ⟶ M ↦ f.app U a) e.hom_inv_id).trans (nativeAppId U a))

private theorem nativeAppPushforward {Y Z : Scheme.{u}} (j : Z ⟶ Y)
    {M N : Z.Modules} (f : M ⟶ N) (U : Y.Opens)
    (a : Γ(M,j ⁻¹ᵁ U)) :
    ((Scheme.Modules.pushforward j).map f).app U a = f.app (j ⁻¹ᵁ U) a := rfl

abbrev pulledRees (j : G ⟶ X) (K : X.IdealSheafData) : GradedQuasicoherentAlgebra G :=
  (GradedQuasicoherentAlgebra.pullback j).obj K.reesAlgebra

abbrev pulledReesGenerators (j : G ⟶ X) (K : X.IdealSheafData) : QuasicoherentSheaf G :=
  degreeOne.obj (pulledRees j K)

abbrev pulledReesSym (j : G ⟶ X) (K : X.IdealSheafData) : GradedQuasicoherentAlgebra G :=
  (gradedSymmetricAlgebra G).obj (pulledReesGenerators j K)

/-- This is the graded multiplication map extending the identity on
the actual pulled Rees degree-one sheaf. -/
def nativePulledReesSymLift (j : G ⟶ X) (K : X.IdealSheafData) :
    pulledReesSym j K ⟶ pulledRees j K :=
  gradedSymmetricAlgebraLift (𝟙 (pulledReesGenerators j K))

def nativePulledReesDegreeIso (j : G ⟶ X) (K : X.IdealSheafData) (n : ℕ) :
    (pulledRees j K).obj.X n ≅ (Scheme.Modules.pullback j).obj (K ^ n).sheaf :=
  eqToIso (pullback_obj_obj_X j K.reesAlgebra n) ≪≫
    (Scheme.Modules.pullback j).mapIso (eqToIso (congrFun K.reesAlgebra_obj_X n))

def nativePulledReesGeneratorIso (j : G ⟶ X) (K : X.IdealSheafData) :
    (pulledReesGenerators j K).obj ≅ (Scheme.Modules.pullback j).obj K.sheaf :=
  nativePulledReesDegreeIso j K 1 ≪≫ eqToIso (by rw [pow_one])

-- The actual symmetric power, with its scheme-module carrier explicit.
abbrev nativePulledReesSymPower (j : G ⟶ X) (K : X.IdealSheafData) (n : ℕ) : G.Modules :=
  (SheafOfModules.symmetricPower G.sheaf n).obj ((Scheme.Modules.pullback j).obj K.sheaf)

def nativePulledReesSymDegreeIso (j : G ⟶ X) (K : X.IdealSheafData) (n : ℕ) :
    (pulledReesSym j K).obj.X n ≅ nativePulledReesSymPower j K n :=
  eqToIso (gradedSymmetricAlgebra_obj_obj_X (pulledReesGenerators j K) n) ≪≫
    (SheafOfModules.symmetricPower G.sheaf n).mapIso (nativePulledReesGeneratorIso j K)

def actual_native_pulled_rees_sym_pow_map (j : G ⟶ X) (K : X.IdealSheafData) (n : ℕ) :
    nativePulledReesSymPower j K n ⟶ (Scheme.Modules.pullback j).obj (K ^ n).sheaf :=
  (nativePulledReesSymDegreeIso j K n).inv ≫
    (nativePulledReesSymLift j K).hom.hom.hom n ≫ (nativePulledReesDegreeIso j K n).hom

theorem nativeIdealProductLE (j : G ⟶ X) (K : X.IdealSheafData) (n : ℕ) :
    j.ker * K ^ n ≤ K ^ n := by
  intro U
  exact Ideal.mul_le_right

/-- The original ambient cokernel receives the symmetric power of the
actual pulled numerator in degree one, pushed forward along the very
same immersion. The target is not a replacement quotient sheaf. -/
def actual_native_pulled_rees_sym_layer_map (j : G ⟶ X) [IsClosedImmersion j]
    (K : X.IdealSheafData) (n : ℕ) :
    (Scheme.Modules.pushforward j).obj (nativePulledReesSymPower j K n) ⟶
      cokernel ((j.ker * K ^ n).sheafHomOfLE (nativeIdealProductLE j K n)) :=
  (Scheme.Modules.pushforward j).map (actual_native_pulled_rees_sym_pow_map j K n) ≫
    (actual_native_ideal_product_layer_pullback_iso j (K ^ n) (nativeIdealProductLE j K n)).inv

def nativePulledReesSymGenerator (j : G ⟶ X) (K : X.IdealSheafData) :
    (pulledRees j K).obj.X 1 ⟶ (pulledReesSym j K).obj.X 1 :=
  (gradedSymmetricAlgebraXOneIso (pulledReesGenerators j K)).inv

theorem actual_native_pulled_rees_sym_generator_comp (j : G ⟶ X) (K : X.IdealSheafData) :
    nativePulledReesSymGenerator j K ≫ (nativePulledReesSymLift j K).hom.hom.hom 1 =
      𝟙 ((pulledRees j K).obj.X 1) := by
  have h := congrArg InducedCategory.Hom.hom
    (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
      (𝟙 (pulledReesGenerators j K)))
  change nativePulledReesSymGenerator j K ≫ (nativePulledReesSymLift j K).hom.hom.hom 1 =
    𝟙 ((pulledRees j K).obj.X 1) at h
  exact h

def nativePulledReesDegreeOneSection (j : G ⟶ X) (K : X.IdealSheafData)
    (U : X.Opens) (V : G.Opens) (hVU : V ≤ j ⁻¹ᵁ U)
    (s : Γ(K.reesAlgebra.obj.X 1,U)) : Γ((pulledRees j K).obj.X 1,V) :=
  (eqToHom (pullback_obj_obj_X j K.reesAlgebra 1).symm).app V
    (j.pullbackSectionsLE (K.reesAlgebra.obj.X 1) U V hVU s)

def nativeReesWord (K : X.IdealSheafData) (U : X.Opens) (m : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,U)) :
    ⨁ n, Γ(K.reesAlgebra.obj.X n,U) :=
  ∏ i, DirectSum.of (fun n ↦ Γ(K.reesAlgebra.obj.X n,U)) 1 (s i)

def nativePulledReesSymWord (j : G ⟶ X) (K : X.IdealSheafData)
    (U : X.Opens) (V : G.Opens) (hVU : V ≤ j ⁻¹ᵁ U) (m : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,U)) :
    ⨁ n, Γ((pulledReesSym j K).obj.X n,V) :=
  ∏ i, DirectSum.of (fun n ↦ Γ((pulledReesSym j K).obj.X n,V)) 1
    ((nativePulledReesSymGenerator j K).app V
      (nativePulledReesDegreeOneSection j K U V hVU (s i)))

/-- All pure ambient products read back in the same pulled Rees algebra,
on every open in the inverse image. This uses the graded ring maps and
the literal degree-one splitting, not a dimension or basis hypothesis. -/
theorem actual_native_pulled_rees_sym_word (j : G ⟶ X) (K : X.IdealSheafData)
    (U : X.Opens) (V : G.Opens) (hVU : V ≤ j ⁻¹ᵁ U) (m : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,U)) :
    CommMon.gradedSectionsMap (nativePulledReesSymLift j K).hom V
      (nativePulledReesSymWord j K U V hVU m s) =
      pullbackGradedSections j K.reesAlgebra hVU (nativeReesWord K U m s) := by
  unfold nativePulledReesSymWord nativeReesWord
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [CommMon.gradedSectionsMap_of, pullbackGradedSections_of]
  let z := nativePulledReesDegreeOneSection j K U V hVU (s i)
  let A : G.Modules := (pulledRees j K).obj.X 1
  let f : A ⟶ (pulledReesSym j K).obj.X 1 := nativePulledReesSymGenerator j K
  let g : (pulledReesSym j K).obj.X 1 ⟶ A := (nativePulledReesSymLift j K).hom.hom.hom 1
  have h : f ≫ g = 𝟙 A := actual_native_pulled_rees_sym_generator_comp j K
  have hz : g.app V (f.app V z) = z :=
    (nativeAppComp f g V z).symm.trans
      ((congrArg (fun u : A ⟶ A ↦ u.app V z) h).trans (nativeAppId V z))
  exact congrArg (DirectSum.of (fun n ↦ Γ((pulledRees j K).obj.X n,V)) 1) hz

/-- The actual native degree map sends the selected degree component of
the pure word to the pullback of the original product numerator.
In particular the source at n=m is the actual symmetric power of the
pulled distinguished ideal, and the target is the actual pulled K^m. -/
theorem actual_native_pulled_rees_sym_pow_word (j : G ⟶ X) (K : X.IdealSheafData)
    (U : X.Opens) (V : G.Opens) (hVU : V ≤ j ⁻¹ᵁ U) (m n : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,U)) :
    Scheme.Modules.Hom.app (actual_native_pulled_rees_sym_pow_map j K n) V
      ((nativePulledReesSymDegreeIso j K n).hom.app V
        (nativePulledReesSymWord j K U V hVU m s n)) =
      j.pullbackSectionsLE (K ^ n).sheaf U V hVU
        ((eqToHom (congrFun K.reesAlgebra_obj_X n)).app U (nativeReesWord K U m s n)) := by
  let a := nativeReesWord K U m s n
  let b := nativePulledReesSymWord j K U V hVU m s n
  let e := nativePulledReesSymDegreeIso j K n
  let c := nativePulledReesSymLift j K
  let p := pullback_obj_obj_X j K.reesAlgebra n
  let g : K.reesAlgebra.obj.X n ⟶ (K ^ n).sheaf := eqToHom (congrFun K.reesAlgebra_obj_X n)
  let v := j.pullbackSectionsLE (K.reesAlgebra.obj.X n) U V hVU a
  have hb : e.inv.app V (e.hom.app V b) = b := nativeAppIsoHomInv e V b
  have h := congrArg (fun z : ⨁ i, Γ((pulledRees j K).obj.X i,V) ↦ z n)
    (actual_native_pulled_rees_sym_word j K U V hVU m s)
  rw [CommMon.gradedSectionsMap_apply, pullbackGradedSections_apply] at h
  change (c.hom.hom.hom n).app V b = (eqToHom p.symm).app V v at h
  have hc : (eqToHom p).app V ((eqToHom p.symm).app V v) = v :=
    nativeAppIsoHomInv (eqToIso p.symm) V v
  change Scheme.Modules.Hom.app (actual_native_pulled_rees_sym_pow_map j K n) V (e.hom.app V b) =
    j.pullbackSectionsLE (K ^ n).sheaf U V hVU (g.app U a)
  let d := nativePulledReesDegreeIso j K n
  calc
    _ = (c.hom.hom.hom n ≫ d.hom).app V (e.inv.app V (e.hom.app V b)) :=
      nativeAppComp e.inv (c.hom.hom.hom n ≫ d.hom) V (e.hom.app V b)
    _ = (c.hom.hom.hom n ≫ d.hom).app V b :=
      congrArg ((c.hom.hom.hom n ≫ d.hom).app V) hb
    _ = d.hom.app V ((c.hom.hom.hom n).app V b) :=
      nativeAppComp (c.hom.hom.hom n) d.hom V b
    _ = d.hom.app V ((eqToHom p.symm).app V v) := congrArg (d.hom.app V) h
    _ = ((Scheme.Modules.pullback j).map g).app V ((eqToHom p).app V ((eqToHom p.symm).app V v)) :=
      nativeAppComp (eqToHom p) ((Scheme.Modules.pullback j).map g) V ((eqToHom p.symm).app V v)
    _ = ((Scheme.Modules.pullback j).map g).app V v :=
      congrArg (((Scheme.Modules.pullback j).map g).app V) hc
    _ = _ := j.pullbackSectionsLE_naturality (K.reesAlgebra.obj.X n) U V hVU g a

/-- On the full inverse image, the same calculation gives the actual
ambient quotient representative, with the literal original `cokernel.π`.
This is valid for every m and n; the weighted block degree uses n=m. -/
theorem actual_native_pulled_rees_sym_layer_word (j : G ⟶ X) [IsClosedImmersion j]
    (K : X.IdealSheafData) (U : X.Opens) (m n : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,U)) :
    (actual_native_pulled_rees_sym_layer_map j K n).app U
      ((nativePulledReesSymDegreeIso j K n).hom.app (j ⁻¹ᵁ U)
        (nativePulledReesSymWord j K U (j ⁻¹ᵁ U) le_rfl m s n)) =
      (cokernel.π ((j.ker * K ^ n).sheafHomOfLE (nativeIdealProductLE j K n))).app U
        ((eqToHom (congrFun K.reesAlgebra_obj_X n)).app U (nativeReesWord K U m s n)) := by
  let E := actual_native_ideal_product_layer_pullback_iso j (K ^ n) (nativeIdealProductLE j K n)
  let a := (eqToHom (congrFun K.reesAlgebra_obj_X n)).app U (nativeReesWord K U m s n)
  let z := (nativePulledReesSymDegreeIso j K n).hom.app (j ⁻¹ᵁ U)
    (nativePulledReesSymWord j K U (j ⁻¹ᵁ U) le_rfl m s n)
  let π := cokernel.π ((j.ker * K ^ n).sheafHomOfLE (nativeIdealProductLE j K n))
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app (K ^ n).sheaf
  have hz := actual_native_pulled_rees_sym_pow_word j K U (j ⁻¹ᵁ U) le_rfl m n s
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply] at hz
  have hp : E.hom.app U (π.app U a) = η.app U a :=
    (nativeAppComp π E.hom U a).symm.trans
      (congrArg (fun f : (K ^ n).sheaf ⟶
          (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj (K ^ n).sheaf) ↦
          f.app U a)
        (actual_native_ideal_product_layer_pullback_iso_π j (K ^ n) (nativeIdealProductLE j K n)))
  have hi : E.inv.app U (E.hom.app U (π.app U a)) = π.app U a :=
    nativeAppIsoHomInv E U (π.app U a)
  change (actual_native_pulled_rees_sym_layer_map j K n).app U z = π.app U a
  calc
    _ = E.inv.app U (((Scheme.Modules.pushforward j).map
        (actual_native_pulled_rees_sym_pow_map j K n)).app U z) :=
      nativeAppComp ((Scheme.Modules.pushforward j).map
        (actual_native_pulled_rees_sym_pow_map j K n)) E.inv U z
    _ = E.inv.app U (Scheme.Modules.Hom.app (actual_native_pulled_rees_sym_pow_map j K n) (j ⁻¹ᵁ U) z) :=
      congrArg (E.inv.app U) (nativeAppPushforward j
        (actual_native_pulled_rees_sym_pow_map j K n) U z)
    _ = E.inv.app U (η.app U a) := congrArg (E.inv.app U) hz
    _ = π.app U a := (congrArg (E.inv.app U) hp).symm.trans hi

end
end EPIPaperI.ActualInitialWeightRees
