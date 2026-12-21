import Accuracy.Optimal.Sectors.Changes

/-! # The per-call price through public and recording isometries -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K : ℕ} {M N W : Register} {b : ℝ}

theorem pull_bound {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {D : Matrix V U ℂ} (h : Dᴴ * D ≤ b • (1 : CMatrix U)) : Bound b D := by
  intro x
  rw [← energy_one,energy_pull,Matrix.mul_one]
  simpa only [energy_scalar,energy_one] using energy_mono h x

theorem extend_le {E : Type} [Fintype E] (M : Register)
    {D : E → Matrix Y X ℂ} {P : Matrix (X × M) N ℂ} {Q : Matrix W (Y × M) ℂ}
    (hd : ∑ e, (D e)ᴴ * D e ≤ b • (1 : CMatrix X)) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) :
    ∑ e, (Live.extend M D P Q e)ᴴ * Live.extend M D P Q e ≤ b • (1 : CMatrix N) := by
  simp only [Live.extend, Iso.pull_chain hq]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  have HE (e : E) :
      (Pᴴ * ((D e)ᴴ ⊗ₖ (1 : CMatrix M))) * ((D e ⊗ₖ (1 : CMatrix M)) * P) =
        Pᴴ * (((D e)ᴴ * D e) ⊗ₖ (1 : CMatrix M)) * P := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc ((D e)ᴴ ⊗ₖ (1 : CMatrix M)),
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_assoc]
  simp only [HE,← Matrix.sum_mul,← Matrix.mul_sum]
  have hs : (∑ e, ((D e)ᴴ * D e) ⊗ₖ (1 : CMatrix M)) =
      (∑ e, (D e)ᴴ * D e) ⊗ₖ (1 : CMatrix M) := by
    ext ⟨a,r⟩ ⟨c,s⟩
    simp [Matrix.sum_apply,Finset.sum_mul]
  rw [hs]
  refine (sandwich_mono (Iso.right_mono hd (zero_le_one : (0:CMatrix M) ≤ 1)) _).trans_eq ?_
  rw [Matrix.smul_kronecker,Matrix.one_kronecker_one,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,hp]

theorem process_le {E : Type} [Fintype E] [DecidableEq E]
    {D : E → Matrix Y X ℂ} {C : Matrix N (E × M) ℂ}
    (hd : ∑ e, (D e)ᴴ * D e ≤ b • (1 : CMatrix X)) (hc : Cᴴ * C = 1) :
    (Live.process D C)ᴴ * Live.process D C ≤ b • (1 : CMatrix (X × M)) := by
  rw [Live.process_factor,Iso.pull_chain (Iso.perm_iso (Iso.left _ hc) _ _),
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Iso.expose_gram]
  refine (Iso.right_mono hd (zero_le_one : (0:CMatrix M) ≤ 1)).trans_eq ?_
  rw [Matrix.smul_kronecker,Matrix.one_kronecker_one]

variable (P : Round (Device k K) X Y) {D B : Box k K}
  {I : ADevice k K M N} {J : BDevice k K N W}

theorem opened_iso (ha : innerStep (T := Device k K) D D = 1) (hi : Iᴴ * I = 1) :
    (P.opened D I)ᴴ * P.opened D I = 1 := by
  exact Iso.perm_iso (Live.process_iso (Y:=P.firstWire) (N:=Register.of (Release k × N))
    (P.firstCall_iso ha) hi) _ _

theorem closed_iso (hb : innerStep (T := Device k K) B B = 1) (hj : Jᴴ * J = 1) :
    (P.closed B J)ᴴ * P.closed B J = 1 :=
  Live.process_iso (X:=P.firstWire) (P.secondCall_iso hb) hj

theorem closed_le (hb : innerStep (T := Device k K) B B ≤ b • (1 : CMatrix (Port k K)))
    (hj : Jᴴ * J = 1) : Bound b (P.closed B J) := by
  apply pull_bound
  apply process_le (X:=P.firstWire) _ hj
  exact extend_le (X:=Device k K) (Y:=Device k K) (N:=P.firstWire)
    (D:=B) P.S hb P.isoV P.isoD

theorem pair_le (ha : innerStep (T := Device k K) D D = 1)
    (hb : innerStep (T := Device k K) B B ≤ b • (1 : CMatrix (Port k K)))
    (hi : Iᴴ * I = 1) (hj : Jᴴ * J = 1) : Bound b (P.interaction D B I J) := by
  intro x
  rw [P.interaction_parts,← Matrix.mulVec_mulVec]
  have hh := (closed_le P hb hj).tensor_left (P.opened D I *ᵥ x)
  rwa [iso_weight (opened_iso P ha hi)] at hh

end QuantumSwitch.Accuracy.Optimal.Sectors
