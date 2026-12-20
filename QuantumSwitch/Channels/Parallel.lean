import QuantumSwitch.Channels.Words
import Mathlib.Data.Matrix.Basis

/-!
# Ordinary parallel queries on word labels

The ordinary tensor power of a channel has the tensor products of all
Kraus strings as a Kraus family. The two fixed basis changes use QIT's
recursive representation of finite registers. Neither of these operations
depends on the channel.
-/

namespace QuantumSwitch.Words

open QIT Matrix Wires

noncomputable section

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I]

theorem tensorPower_map_entry (Φ : Channel A B) (n : ℕ)
    (x y : Words n A) (u v : Words n B) :
    (Φ.tensorPower n).map
      (Matrix.single ((tensorPowerEquiv n).symm x) ((tensorPowerEquiv n).symm y) 1)
      ((tensorPowerEquiv n).symm u) ((tensorPowerEquiv n).symm v) =
      ∏ j, Φ.map (Matrix.single (x j) (y j) 1) (u j) (v j) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    change Matrix.single (PUnit.unit : PUnit) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit = _
    simp
  | succ n ih =>
    change (Φ.prod (Φ.tensorPower n)).map
      (Matrix.single (x 0, (tensorPowerEquiv n).symm (Fin.tail x))
        (y 0, (tensorPowerEquiv n).symm (Fin.tail y)) 1)
      (u 0, (tensorPowerEquiv n).symm (Fin.tail u))
      (v 0, (tensorPowerEquiv n).symm (Fin.tail v)) = _
    rw [single_prod_eq_kronecker_single, prod_map, Fin.prod_univ_succ]
    exact congrArg (fun z => Φ.map (Matrix.single (x 0) (y 0) 1) (u 0) (v 0) * z)
      (ih (Fin.tail x) (Fin.tail y) (Fin.tail u) (Fin.tail v))

def pack (A : Type) [Fintype A] [DecidableEq A] (n : ℕ) :
    Channel (Words n A) (TensorPower A n) :=
  Channel.reindex (tensorPowerEquiv n).symm

def unpack (B : Type) [Fintype B] [DecidableEq B] (n : ℕ) :
    Channel (TensorPower B n) (Words n B) :=
  Channel.reindex (tensorPowerEquiv n)

/-- One block of n parallel queries in word order. -/
def parallel (Φ : Channel A B) (n : ℕ) : Channel (Words n A) (Words n B) :=
  (unpack B n).comp ((Φ.tensorPower n).comp (pack A n))

theorem parallel_entry (Φ : Channel A B) (n : ℕ)
    (x y : Words n A) (u v : Words n B) :
    (parallel Φ n).map (Matrix.single x y 1) u v =
      ∏ j, Φ.map (Matrix.single (x j) (y j) 1) (u j) (v j) := by
  rw [parallel, Wires.comp_map, Wires.comp_map, pack, unpack, reindex_map,
    reindex_map, Matrix.submatrix_single_equiv]
  exact tensorPower_map_entry Φ n x y u v

theorem kraus_entry (K : I → Matrix B A ℂ) (x y : A) (u v : B) :
    MatrixMap.ofKraus K (Matrix.single x y 1) u v = ∑ i, K i u x * star (K i v y) := by
  change MatrixMap.choi (MatrixMap.ofKraus K) (x,u) (y,v) = _
  rw [MatrixMap.choi_ofKraus]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- All ordinary calls are independent. The full string of Kraus labels is
summed out rather than made available as a quantum register. -/
theorem parallel_kraus (Φ : Channel A B) {K : I → Matrix B A ℂ}
    (h : Φ.map = MatrixMap.ofKraus K) (n : ℕ) :
    (parallel Φ n).map = MatrixMap.ofKraus (fun i : Words n I =>
      tensor (fun j => K (i j))) := by
  apply MatrixMap.choi_inj
  ext ⟨x,u⟩ ⟨y,v⟩
  change (parallel Φ n).map (Matrix.single x y 1) u v =
    MatrixMap.ofKraus (fun i : Words n I => tensor (fun j => K (i j)))
      (Matrix.single x y 1) u v
  rw [parallel_entry, kraus_entry]
  simp_rw [h, kraus_entry]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.prod_mul_distrib]

end

end QuantumSwitch.Words
