import EPIPaperISexticOriginalCobleWNamedBidegreeZeroFrameIso

/-! The CHOSEN power isomorphism of the actual named W line, starting
with the normalized actual structural unit frame and then using the
literal native tensor addition iso. The original previously proposed
bare Nonempty tensor power result is retained as a corollary, not
duplicated with arbitrary choices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q

private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q

def originalCobleWNamedBidegreeDegreeTransport
    {n n' : ℤ} {q q' : ℕ} (hn : n=n') (hq : q=q') :
    Dn K v p_z n q ≅ Dn K v p_z n' q' :=
  eqToIso (congrArg₂ (Dn K v p_z) hn hq)

theorem original_Coble_W_named_bidegree_degree_transport_readback
    {n n' : ℤ} {q q' : ℕ} (hn : n=n') (hq : q=q')
    (i : Cell.{u}) (U : (W K v).Opens) (hU : U≤C K v p_z i) :
    (originalCobleWNamedBidegreeDegreeTransport K v p_z hn hq).hom.app U
        ((F K v p_z n q).on i U hU) = (F K v p_z n' q').on i U hU := by
  subst n'
  subst q'
  rfl

def originalCobleWNamedBidegreeTensorPowerFrameIso (n : ℤ) (q : ℕ) :
    (k : ℕ) → nativeSiteTensorPower (W K v) (Dn K v p_z n q) k ≅
      Dn K v p_z ((k:ℤ)*n) (k*q)
  | 0 => originalCobleWNamedBidegreeZeroFrameIso K v p_z ≪≫
      originalCobleWNamedBidegreeDegreeTransport K v p_z
        (by simp : (0:ℤ)=((0:ℕ):ℤ)*n) (by simp : 0=0*q)
  | k+1 =>
      TauCeti.SheafOfModules.tensorProductCongrLeft (W K v).sheaf (N := Dn K v p_z n q)
        (originalCobleWNamedBidegreeTensorPowerFrameIso n q k) ≪≫
      originalCobleWNamedBidegreeTensorIso K v p_z ((k:ℤ)*n) (k*q) n q ≪≫
      originalCobleWNamedBidegreeDegreeTransport K v p_z
        (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] :
          (k:ℤ)*n+n=(((k+1:ℕ):ℤ)*n))
        ((Nat.succ_mul k q).symm : k*q+q=(k+1)*q)

theorem original_Coble_W_named_bidegree_tensor_power_iso (n : ℤ) (q k : ℕ) :
    Nonempty (nativeSiteTensorPower (W K v) (Dn K v p_z n q) k ≅ Dn K v p_z ((k:ℤ)*n) (k*q)) :=
  ⟨originalCobleWNamedBidegreeTensorPowerFrameIso K v p_z n q k⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
