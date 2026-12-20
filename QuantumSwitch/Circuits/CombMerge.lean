import QuantumSwitch.Circuits.Comb

/-!
# Coherent implementation of classical branching in a fixed order

The direct sum of the different branch memories carries the outcome
through every subsequent query. The isometry equation for the first
step follows from normalization of the whole instrument. The final
discard traces away all cross terms between different outcomes.
-/

open QIT Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Comb

variable {T X Y : Register} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev sumReg (R : ι → Register) := Register.of (Σ i, (R i).basis)

private def proj (R : ι → Register) (i : ι) : Matrix (R i) (sumReg R) ℂ :=
  Matrix.of fun r a => if (⟨i,r⟩ : sumReg R) = a then 1 else 0

private def cut (T : Register) (R : ι → Register) (i : ι) :
    Matrix (T × R i) (T × sumReg R) ℂ :=
  (1 : CMatrix T) ⊗ₖ proj R i

private def pack {R : ι → Register} (U : ∀ i, Matrix (T × R i) X ℂ) :
    Matrix (T × sumReg R) X ℂ :=
  Matrix.of fun a x => U a.2.1 (a.1,a.2.2) x

private theorem cut_apply (R : ι → Register) (i : ι) (a : T × R i) (b : T × sumReg R) :
    cut T R i a b = if (a.1,(⟨i,a.2⟩ : sumReg R)) = b then 1 else 0 := by
  rcases b with ⟨u,q⟩
  by_cases h : a.1 = u <;> simp [cut, proj, Matrix.one_apply, h]

private theorem cut_pack {R : ι → Register} (U : ∀ i, Matrix (T × R i) X ℂ) (i : ι) :
    cut T R i * pack U = U i := by
  ext ⟨a,r⟩ x
  simp [Matrix.mul_apply, cut_apply, pack]

private theorem pack_gram {R : ι → Register} (U : ∀ i, Matrix (T × R i) X ℂ) :
    (pack U)ᴴ * pack U = ∑ i, (U i)ᴴ * U i := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, pack, Matrix.of_apply, Fintype.sum_sigma]
  exact Finset.sum_comm

private theorem cut_gram (T : Register) (R : ι → Register) :
    ∑ i, (cut T R i)ᴴ * cut T R i = 1 := by
  have he : pack (X := T.tensor (sumReg R)) (cut T R) = 1 := by
    ext ⟨a,i,r⟩ b
    simp only [pack, Matrix.of_apply, cut_apply, Matrix.one_apply]
  rw [← pack_gram (X := T.tensor (sumReg R)) (cut T R), he, Matrix.conjTranspose_one, Matrix.one_mul]

private theorem cut_kron (R : ι → Register) (i : ι) (A : CMatrix T) :
    cut T R i * (A ⊗ₖ (1 : CMatrix (sumReg R))) =
      (A ⊗ₖ (1 : CMatrix (R i))) * cut T R i := by
  simp only [cut, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem cut_pass (R : ι → Register) (i : ι) (A : Channel T T)
    (U : ∀ i, Matrix (T × R i) X ℂ) (ρ : CMatrix X) :
    lift (cut T R i) (MatrixMap.kron A.map (Channel.idChannel (sumReg R)).map
         (pack U * ρ * (pack U)ᴴ)) =
      MatrixMap.kron A.map (Channel.idChannel (R i)).map (U i * ρ * (U i)ᴴ) := by
  obtain ⟨L,hL⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  have he (e : T × T) :
      cut T R i * ((L e ⊗ₖ (1 : CMatrix (sumReg R))) * pack U) =
        (L e ⊗ₖ (1 : CMatrix (R i))) * U i := by
    rw [← Matrix.mul_assoc, cut_kron, Matrix.mul_assoc, cut_pack]
  rw [hL, kraus_memory, kraus_memory, lift_apply]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    congrArg (fun B => B * ρ * Bᴴ) (he e)


theorem exists_finish (c : Comb T X Y 0) :
    ∃ K : Register, ∃ D : K → Matrix Y X ℂ, ∃ hD : ∑ k, (D k)ᴴ * D k = 1,
      c = finish K D hD := by
  cases c with
  | finish K D hD => exact ⟨K, D, hD, rfl⟩

theorem exists_step (c : Comb T X Y (n+1)) :
    ∃ R : Register, ∃ U : Matrix (T × R) X ℂ, ∃ hU : Uᴴ * U = 1,
      ∃ next : Comb T (T.tensor R) Y n, c = step R U hU next := by
  cases c with
  | step R U hU next => exact ⟨R, U, hU, next, rfl⟩

variable {Z : ι → Register}

private theorem finish_gram (K : ι → Register) (D : ∀ i, K i → Matrix Y (Z i) ℂ)
    (hD : ∀ i, ∑ k, (D i k)ᴴ * D i k = 1)
    (Q : ∀ i, Matrix (Z i) X ℂ) (hQ : ∑ i, (Q i)ᴴ * Q i = 1) :
    ∑ k : sumReg K, (D k.1 k.2 * Q k.1)ᴴ * (D k.1 k.2 * Q k.1) = 1 := by
  rw [Fintype.sum_sigma, ← hQ]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (Q i)ᴴ * (∑ k, (D i k)ᴴ * D i k) * Q i := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hD i, Matrix.mul_one]

private theorem step_gram (R : ι → Register) (U : ∀ i, Matrix (T × R i) (Z i) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (Q : ∀ i, Matrix (Z i) X ℂ) (hQ : ∑ i, (Q i)ᴴ * Q i = 1) :
    (pack (fun i => U i * Q i))ᴴ * pack (fun i => U i * Q i) = 1 := by
  rw [pack_gram, ← hQ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i)ᴴ, hU i,
    Matrix.one_mul]

/-- Coherently store the outcome of a normalized family of one-Kraus
operations and select a continuation without changing its query order.
The same resulting comb works for every sequence of channels. -/
theorem merge (Q : ∀ i, Matrix (Z i) X ℂ) (hQ : ∑ i, (Q i)ᴴ * Q i = 1)
    (c : ∀ i, Comb T (Z i) Y n) :
    ∃ b : Comb T X Y n, ∀ (A : Fin n → Channel T T) (ρ : CMatrix X),
      b.run (fun j => (A j).map) ρ =
        ∑ i, (c i).run (fun j => (A j).map) (Q i * ρ * (Q i)ᴴ) := by
  induction n generalizing X Z with
  | zero =>
    choose K D hD he using fun i => (c i).exists_finish
    refine ⟨finish (sumReg K) (fun k => D k.1 k.2 * Q k.1) (finish_gram K D hD Q hQ), ?_⟩
    intro A ρ
    simp only [he, run, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sigma,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  | succ n ih =>
    choose R U hU next he using fun i => (c i).exists_step
    obtain ⟨b, hb⟩ := ih (X := T.tensor (sumReg R)) (Z := fun i => T.tensor (R i))
      (cut T R) (cut_gram T R) next
    refine ⟨step (sumReg R) (pack (fun i => U i * Q i)) (step_gram R U hU Q hQ) b, ?_⟩
    intro A ρ
    rw [run_step_apply, hb (fun j => A j.succ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [he, run_step_apply, ← lift_apply, cut_pass]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end QuantumSwitch.Comb
