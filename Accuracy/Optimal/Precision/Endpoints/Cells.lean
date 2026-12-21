import Accuracy.Optimal.Precision.Pieces

/-! # One A record and two outside endpoint coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

abbrev EndSpace (k q : ℕ) := Fin k × Tape k q × Fin k

def point (s : Fin q) (c e : Bit) (l m : Pair k) : CMatrix (EndSpace k q) :=
  columnUnit l ⊗ₖ (atSite s (stripCell c e (columnUnit l) (columnUnit m)) ⊗ₖ columnUnit m)

def atom (s : Fin q) (c e : Bit) (p r : Pair k) :=
  point s c e (p.1,r.1) (p.2,r.2)

variable (s : Fin q) (c d e : Bit)

theorem atom_star (p r : Pair k) : (atom s c e p r)ᴴ = atom s e c r p := by
  simp only [atom,point,Matrix.conjTranspose_kronecker,site_adjoint,strip_adj,col_adj]

theorem atom_mul (p r v w : Pair k) :
    atom s c d p r * atom s d e v w =
      if r = v then atom s c e p w else 0 := by
  rcases r with ⟨x,y⟩
  rcases v with ⟨i,j⟩
  simp only [atom,point,← Matrix.mul_kronecker_mul,SiteOp.mul,strip_mul,col_mul,Prod.mk.injEq]
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hx,hy]

def transfer (k : ℕ) (s : Fin q) (c e : Bit) :=
  ∑ p : Pair k, ∑ r, atom s c e p r

theorem transfer_star : (transfer k s c e)ᴴ = transfer k s e c := by
  simp only [transfer,Matrix.conjTranspose_sum,atom_star]
  rw [Finset.sum_comm]

theorem transfer_mul :
    transfer k s c d * transfer k s d e = (k:ℂ)^2 • transfer k s c e := by
  simp only [transfer,Matrix.sum_mul,Matrix.mul_sum,atom_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]
  rw [Finset.sum_comm]


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
