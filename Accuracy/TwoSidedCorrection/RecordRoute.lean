import Accuracy.TwoSidedCorrection.Encoding
import Accuracy.TwoSidedCorrection.LocalMoments

/-!
# Selection of a receiver and its private record

Equation (111) is stated for rectangular matrices. The second component
of an output pair can therefore be the private environment of an A call.
Only the system projection of this permutation is used by the circuit.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open Finset Ports Program
open scoped Kronecker

noncomputable section

variable {T U W : Type} {k : ℕ}

abbrev Unused (k : ℕ) (T U : Type) := Label k T × Words k U

def extract (W : Type) (s : Fin (k+1)) : Words (k+1) W ≃ W × Words k W :=
  (Equiv.funSplitAt s W).trans
    ((Equiv.refl W).prodCongr ((finSuccAboveEquiv s).symm.arrowCongr (Equiv.refl W)))

theorem extract_apply (w : Words (k+1) W) (s : Fin (k+1)) :
    extract W s w = (w s, w ∘ s.succAbove) := rfl

def arrange (k : ℕ) (T U : Type) :
    (Label k T × Words (k+1) U) ≃ U × Unused k T U where
  toFun x := ((extract U x.1.1 x.2).1,x.1,(extract U x.1.1 x.2).2)
  invFun x := (x.2.1,(extract U x.2.1.1).symm (x.1,x.2.2))
  left_inv x := by simp
  right_inv x := by simp

def power (k : ℕ) (A : Matrix U T ℂ) := Words.tensor (fun _ : Fin k => A)

theorem select_entry (A : Matrix U T ℂ) (s : Fin (k+1)) (u : U) (w : Words k U)
    (v : Words (k+1) T) :
    power (k+1) A ((extract U s).symm (u,w)) v =
      A u (v s) * power k A w (v ∘ s.succAbove) := by
  have h := (extract U s).apply_symm_apply (u,w)
  rw [extract_apply] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change ((extract U s).symm (u,w)) s = u at h₁
  change (extract U s).symm (u,w) ∘ s.succAbove = w at h₂
  rw [power, Words.tensor_entry, Fin.prod_univ_succAbove _ s, h₁]
  exact congrArg _ (prod_congr rfl fun i _ =>
    congrArg (fun x => A x (v (s.succAbove i))) (congrFun h₂ i))

variable [DecidableEq T]

def remaining (k : ℕ) (A : Matrix U T ℂ) :=
  (1 : Matrix (Label k T) (Label k T) ℂ) ⊗ₖ power k A

def selected (k : ℕ) (A : Matrix U T ℂ) :=
  ((1 : Matrix (Label k T) (Label k T) ℂ) ⊗ₖ power (k+1) A).submatrix
    (arrange k T U).symm id

theorem select_power (A : Matrix U T ℂ) :
    selected k A = (A ⊗ₖ remaining k A).submatrix id (arrange k T T) := by
  ext ⟨x,a,u⟩ ⟨b,v⟩
  change (1 : Matrix (Label k T) (Label k T) ℂ) a b *
    power (k+1) A ((extract U a.1).symm (x,u)) v =
    A x (v b.1) * ((1 : Matrix (Label k T) (Label k T) ℂ) a b *
      power k A u (v ∘ b.1.succAbove))
  by_cases he : a = b
  · subst b
    rw [select_entry, Matrix.one_apply_eq, one_mul, one_mul]
  rw [Matrix.one_apply_ne he, zero_mul, zero_mul, mul_zero]

def stock (η : Matrix (Words k T) (Words k T) ℂ) (u : Unused k T T) : ℂ :=
  portScale k * η u.1.2 u.2

theorem encoding_arrange (η : Matrix (Words k T) (Words k T) ℂ) :
    encoding η = (single T (stock η)).submatrix (arrange k T T) id := by
  ext ⟨a,v⟩ x
  by_cases he : x = v a.1 <;>
    simp [encoding, single, arrange, extract_apply, stock, he, eq_comm]

variable [Fintype T] [Fintype U]

omit [Fintype T] in
theorem power_iso {A : Matrix U T ℂ} (ha : Aᴴ * A = 1) :
    (power k A)ᴴ * power k A = 1 := by
  rw [power, Words.tensor_adjoint, Words.tensor_mul]
  simp only [ha, Words.tensor_one]

theorem remaining_iso {A : Matrix U T ℂ} (ha : Aᴴ * A = 1) :
    (remaining k A)ᴴ * remaining k A = 1 := by
  rw [remaining, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, power_iso ha, Matrix.one_kronecker_one]

theorem selected_iso {A : Matrix U T ℂ} (ha : Aᴴ * A = 1) :
    (selected k A)ᴴ * selected k A = 1 := by
  rw [select_power, conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ha, remaining_iso ha,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end

end QuantumSwitch.Accuracy.TwoSided.Routing
