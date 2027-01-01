import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairCoordinates
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic

/-! A literal rank-two conormal frame on every actual affine second-centre
regular pair of the original first family. The scalars are the actual
centre quotient A/I; this is I/I², not its zero image ideal. Build the
frame from the independently proved two-coefficient zero test. -/
noncomputable section
universe u
namespace EPIPaperI.ActualConormalPairFrame
set_option autoImplicit false
variable {A : Type u} [CommRing A] (I : Ideal A) (t g : I)

/-- The two actual coefficient classes multiply the two given cotangent classes. -/
def pairCotangentMap : (A ⧸ I) × (A ⧸ I) →ₗ[A ⧸ I] I.Cotangent :=
  (LinearMap.toSpanSingleton (A ⧸ I) I.Cotangent (I.toCotangent t)).coprod
    (LinearMap.toSpanSingleton (A ⧸ I) I.Cotangent (I.toCotangent g))

theorem pairCotangentMap_read (a b : A) :
    pairCotangentMap I t g (Ideal.Quotient.mk I a,Ideal.Quotient.mk I b) =
      I.toCotangent (a • t + b • g) := by
  change (Ideal.Quotient.mk I a) • I.toCotangent t +
    (Ideal.Quotient.mk I b) • I.toCotangent g = _
  rw [show (Ideal.Quotient.mk I a) • I.toCotangent t = a • I.toCotangent t from
      algebraMap_smul (A ⧸ I) a (I.toCotangent t),
    show (Ideal.Quotient.mk I b) • I.toCotangent g = b • I.toCotangent g from
      algebraMap_smul (A ⧸ I) b (I.toCotangent g),
    ← I.toCotangent.map_smul,← I.toCotangent.map_smul,← I.toCotangent.map_add]

theorem pairCotangentMap_bijective
    (hI : I = Ideal.span (insert t.val (Set.singleton g.val)))
    (hz : ∀ a b : A, I.toCotangent (a • t+b • g)=0 ↔
      Ideal.Quotient.mk I a=0 ∧ Ideal.Quotient.mk I b=0) :
    Function.Bijective (pairCotangentMap I t g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective x.1
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective x.2
    have hxy : (Ideal.Quotient.mk I a,Ideal.Quotient.mk I b)=x := Prod.ext ha hb
    have hz' : I.toCotangent (a • t+b • g)=0 :=
      (pairCotangentMap_read I t g a b).symm.trans
        ((congrArg (pairCotangentMap I t g) hxy).trans hx)
    obtain ⟨ha',hb'⟩ := (hz a b).mp hz'
    exact hxy.symm.trans (Prod.ext ha' hb')
  · intro x
    obtain ⟨z,rfl⟩ := I.toCotangent_surjective x
    have hmem : z.val ∈ Ideal.span ({t.val,g.val} : Set A) := hI ▸ z.property
    obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hmem
    have he : a • t + b • g=z := Subtype.ext hab
    exact ⟨(Ideal.Quotient.mk I a,Ideal.Quotient.mk I b),
      (pairCotangentMap_read I t g a b).trans (congrArg I.toCotangent he)⟩

/-- The actual two generators yield an isomorphism over the actual
centre quotient, retaining the specified basis reads. -/
def pairCotangentFrame
    (hI : I = Ideal.span (insert t.val (Set.singleton g.val)))
    (hz : ∀ a b : A, I.toCotangent (a • t+b • g)=0 ↔
      Ideal.Quotient.mk I a=0 ∧ Ideal.Quotient.mk I b=0) :
    ((A ⧸ I) × (A ⧸ I)) ≃ₗ[A ⧸ I] I.Cotangent :=
  LinearEquiv.ofBijective (pairCotangentMap I t g) (pairCotangentMap_bijective I t g hI hz)

theorem pairCotangentFrame_read
    (hI : I = Ideal.span (insert t.val (Set.singleton g.val)))
    (hz : ∀ a b : A, I.toCotangent (a • t+b • g)=0 ↔
      Ideal.Quotient.mk I a=0 ∧ Ideal.Quotient.mk I b=0) (a b : A) :
    pairCotangentFrame I t g hI hz (Ideal.Quotient.mk I a,Ideal.Quotient.mk I b)=
      I.toCotangent (a • t+b • g) :=
  pairCotangentMap_read I t g a b

end EPIPaperI.ActualConormalPairFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry BiranII
open EPIPaperI.ActualConormalPairFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev rT := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev A (r : rT K v) := Γ(originalCobleDVRFirstGlued K v,r.U.val)
private abbrev I (r : rT K v) := (originalCobleDVRSecondCenter K v).ideal r.U
private abbrev t (r : rT K v) : I K v r := ⟨r.tτ.val,r.tτ.property.1⟩
private abbrev g (r : rT K v) : I K v r := ⟨r.tg.val,r.tg.property.1⟩

private theorem actualPairFrame_zero (r : rT K v) (a b : A K v r) :
    (I K v r).toCotangent (a • t K v r+b • g K v r)=0 ↔
      Ideal.Quotient.mk (I K v r) a=0 ∧ Ideal.Quotient.mk (I K v r) b=0 :=
  originalCobleDVRSecond_actual_pair_cotangent_vanish_iff K v r a b
    (a • t K v r+b • g K v r).property

def originalCobleDVRSecondActualConormalPairFrame (r : rT K v) :
    ((A K v r ⧸ I K v r) × (A K v r ⧸ I K v r)) ≃ₗ[A K v r ⧸ I K v r] (I K v r).Cotangent :=
  pairCotangentFrame (I K v r) (t K v r) (g K v r) r.pair (actualPairFrame_zero K v r)

/-- Literal two-class readback on the actual original affine pair. -/
theorem original_Coble_DVR_second_actual_conormal_pair_frame_read
    (r : rT K v) (a b : A K v r) :
    originalCobleDVRSecondActualConormalPairFrame K v r
      (Ideal.Quotient.mk (I K v r) a,Ideal.Quotient.mk (I K v r) b)=
        (I K v r).toCotangent (a • t K v r+b • g K v r) :=
  pairCotangentFrame_read (I K v r) (t K v r) (g K v r) r.pair (actualPairFrame_zero K v r) a b

end EPIPaperISexticProj.E0AlgebraicSpecialization
