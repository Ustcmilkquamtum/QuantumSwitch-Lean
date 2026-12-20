import QuantumSwitch.Haar.Coherent

/-! # The Kraus product contraction, in input-first coordinates -/

open Finset Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

abbrev StiefelArray (K R : Type) := Matrix (K × R) K ℂ
abbrev Coeffs (K R : Type) := K → K → BiPoly (K × R) K
abbrev States (K : Type) := K × K → ℂ

variable {K R : Type} [Fintype K]

def opBlock (W : StiefelArray K R) (i : R) : Matrix K K ℂ :=
  Matrix.of fun b a => W (b,i) a

def productMap (W V : StiefelArray K R) : Matrix (K × K) (R × R) ℂ :=
  Matrix.of fun p t => (opBlock V t.2 * opBlock W t.1) p.2 p.1

def ket (W V : StiefelArray K R) (F : Coeffs K R) : States K :=
  fun p => bvalue W V (F p.1 p.2)

def opened (F : Coeffs K R) (i j : R) : BiPoly (K × R) K :=
  ∑ a, ∑ b, ∑ c, mixed ((c,i),a) ((b,j),c) (F a b)

def twistAll [DecidableEq K] (n m : ℕ) (F : Coeffs K R) (z w : ℂ) : Coeffs K R :=
  fun a b => twist n m (F a b) z w

variable [Fintype R] [DecidableEq K] [DecidableEq R] [Nonempty K] [Nonempty R]
  (ι : K ↪ K × R)

def chain (F : Coeffs K R) (i j : R) : Cont (K × R) :=
  ∑ a, ∑ b, ∑ c, bra ι ((c,i),a) ((b,j),c) (F a b)

theorem chain_apply (F : Coeffs K R) (i j : R) (X : Pairs (K × R)) :
    chain ι F i j X = ∑ a, ∑ b, ∑ c,
      conj (X.1.val (c,i) (ι a)) * conj (X.2.val (b,j) (ι c)) * ev ι (F a b) X := by
  simp only [chain,ContinuousMap.sum_apply,bra_apply]

theorem chain_product (F : Coeffs K R) (i j : R) (X : Pairs (K × R)) :
    chain ι F i j X =
      ((productMap (cols ι X.1) (cols ι X.2))ᴴ *ᵥ ket (cols ι X.1) (cols ι X.2) F) (i,j) := by
  simp only [chain_apply,ev_apply,productMap,ket,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.of_apply,Matrix.mul_apply,opBlock, ← starRingEnd_apply, map_sum,map_mul,
    sum_mul,cols,Matrix.submatrix_apply,id_eq]
  simp only [mul_comm]

theorem chain_extracts (hd : Fintype.card K < Fintype.card (K × R))
    {n m N M : ℕ} (hn : n ≤ N) (hm : m ≤ M) {F : Coeffs K R}
    (hf : ∀ a b, BiHom n m (F a b)) (i j : R) :
    Extracts ι N M n m (fun z w => chain ι (twistAll n m F z w) i j) (opened F i j) := by
  exact Extracts.sum univ (F := fun a z w =>
      ∑ b, ∑ c, bra ι ((c,i),a) ((b,j),c) (twist n m (F a b) z w))
    (fun a _ => Extracts.sum univ (F := fun b z w =>
      ∑ c, bra ι ((c,i),a) ((b,j),c) (twist n m (F a b) z w))
    (fun b _ => Extracts.sum univ (F := fun c z w =>
      bra ι ((c,i),a) ((b,j),c) (twist n m (F a b) z w))
    (fun c _ => Extracts.entry ι hd ((c,i),a) ((b,j),c) hn hm (hf a b))))

omit [Fintype R] [DecidableEq R] [Nonempty K] [Nonempty R] in
theorem twistAll_one {n m : ℕ} {F : Coeffs K R} (h : ∀ a b, BiHom n m (F a b)) :
    twistAll n m F 1 1 = F := by funext a b; exact twist_one (h a b)

end QuantumSwitch.Haar
