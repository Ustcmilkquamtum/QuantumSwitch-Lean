import QuantumSwitch.Circuits.Kraus

/-!
# Purified circuits in a fixed query order

The accessible register between queries can change at each time. A step
uses a fixed isometry before the query, with the oracle environment
inaccessible to all later steps. Only the final operation discards a
register. The Kraus amplitudes keep a separate coordinate for each query
environment, even if several oracles describe the same channel.
-/

open QIT Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch

/-- A finite pure comb with memory and a final discarded register. -/
inductive Comb (T : Register) : Register → Register → ℕ → Type 1 where
  | finish {X Y : Register} (K : Register) (D : K → Matrix Y X ℂ)
      (hD : ∑ k, (D k)ᴴ * D k = 1) : Comb T X Y 0
  | step {X Y : Register} {n : ℕ} (R : Register) (U : Matrix (T × R) X ℂ)
      (hU : Uᴴ * U = 1) (next : Comb T (T.tensor R) Y n) : Comb T X Y (n+1)

namespace Comb

variable {T X Y Z R : Register} {n : ℕ}

abbrev env {X Y : Register} {n : ℕ} (c : Comb T X Y n) : Register :=
  match c with
  | finish K _ _ => K
  | step _ _ _ next => next.env

/-- Matrix amplitude for fixed oracle Kraus coordinates. -/
def amp {X Y : Register} {n : ℕ} (c : Comb T X Y n)
    (A : Fin n → CMatrix T) : c.env → Matrix Y X ℂ :=
  match c with
  | finish _ D _ => D
  | step R U _ next =>
    fun k => next.amp (fun j => A j.succ) k * ((A 0 ⊗ₖ (1 : CMatrix R)) * U)

/-- One Kraus operator between possibly different spaces. -/
def lift {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix B A ℂ) : MatrixMap A B :=
  MatrixMap.ofKraus (fun _ : Unit => U)

@[simp] theorem lift_apply {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix B A ℂ) (ρ : CMatrix A) : lift U ρ = U * ρ * Uᴴ := by
  simp [lift, MatrixMap.ofKraus]

def run {X Y : Register} {n : ℕ} (c : Comb T X Y n)
    (A : Fin n → MatrixMap T T) : MatrixMap X Y :=
  match c with
  | finish _ D _ => MatrixMap.ofKraus D
  | step R U _ next =>
    (next.run (fun j => A j.succ)).comp
      ((MatrixMap.kron (A 0) (Channel.idChannel R).map).comp (lift U))

theorem run_step_apply (R : Register) (U : Matrix (T × R) X ℂ) (hU : Uᴴ * U = 1)
    (next : Comb T (T.tensor R) Y n) (A : Fin (n+1) → MatrixMap T T) (ρ : CMatrix X) :
    (step R U hU next).run A ρ = next.run (fun j => A j.succ)
      (MatrixMap.kron (A 0) (Channel.idChannel R).map (U * ρ * Uᴴ)) := by
  rw [run, LinearMap.comp_apply, LinearMap.comp_apply, lift_apply]


theorem kraus_memory {E : Type} [Fintype E] (R : Register) (A : E → CMatrix T) :
    MatrixMap.kron (MatrixMap.ofKraus A) (Channel.idChannel R).map =
      MatrixMap.ofKraus (fun e => A e ⊗ₖ (1 : CMatrix R)) := by
  apply MatrixMap.choi_inj
  ext ⟨⟨i,j⟩,b⟩ ⟨⟨k,l⟩,b'⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
    Channel.idChannel, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  simp [Matrix.sum_apply, Finset.sum_mul]

private theorem kraus_step {E K : Type} [Fintype E] [Fintype K]
    (R : Register) (U : Matrix (T × R) X ℂ) (A : E → CMatrix T)
    (D : ((Fin n → E) × K) → Matrix Y (T × R) ℂ) :
    (MatrixMap.ofKraus D).comp
      ((MatrixMap.kron (MatrixMap.ofKraus A) (Channel.idChannel R).map).comp (lift U)) =
    MatrixMap.ofKraus (fun q : (Fin (n+1) → E) × K =>
      D ((fun j => q.1 j.succ), q.2) * ((A (q.1 0) ⊗ₖ (1 : CMatrix R)) * U)) := by
  rw [kraus_memory]
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_apply]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Matrix.mul_sum, Matrix.sum_mul]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp
    (fun q => ∑ k, D ((fun j => q j.succ), k) * ((A (q 0) ⊗ₖ (1 : CMatrix R)) * U) * ρ *
      (D ((fun j => q j.succ), k) * ((A (q 0) ⊗ₖ (1 : CMatrix R)) * U))ᴴ)]
  simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  rw [Finset.sum_comm]

/-- Independently label each query by one Kraus coordinate. -/
theorem ofKraus_run (c : Comb T X Y n) {E : Type} [Fintype E]
    (A : Fin n → E → CMatrix T) :
    c.run (fun i => MatrixMap.ofKraus (A i)) =
      MatrixMap.ofKraus (fun k : (Fin n → E) × c.env =>
        c.amp (fun i => A i (k.1 i)) k.2) := by
  induction c with
  | finish K D hD =>
    apply LinearMap.ext
    intro ρ
    simp [run, amp, MatrixMap.ofKraus, Fintype.sum_prod_type]
  | step R U hU next ih =>
    rw [run, ih (fun i => A i.succ), kraus_step]
    rfl

theorem run_tp (c : Comb T X Y n) (A : Fin n → MatrixMap T T)
    (h : ∀ i, MatrixMap.IsTracePreserving (A i)) : MatrixMap.IsTracePreserving (c.run A) := by
  induction c with
  | finish K D hD =>
    rw [run]
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using hD
  | step R U hU next ih =>
    intro ρ
    rw [run_step_apply, ih _ (fun i => h i.succ),
      MatrixMap.isTracePreserving_kron _ _ (h 0) (Channel.idChannel R).tracePreserving,
      Matrix.trace_mul_cycle, hU, Matrix.one_mul]

end Comb
end QuantumSwitch
