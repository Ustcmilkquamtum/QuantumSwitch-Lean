import Accuracy.TwoSidedCorrection.ReceiverKraus
import Accuracy.TwoSidedCorrection.ZeroFrame

/-!
# The encoded-target arm with actual query holes

Its selected Kraus index comes from the same receiver word as in the
retained-target arm. The unused receivers are left in their common order.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open QIT Program Ports Wires Finset
open scoped Kronecker

noncomputable section

abbrev MemoryA₀ (k n : ℕ) (T : Type) := Label k T × Visible n T
abbrev MemoryB₀ (k n : ℕ) (T : Type) := Unused k T T × Visible n T

variable {T A E : Type} [Fintype T] [Fintype A] [Fintype E]
  [DecidableEq T] [DecidableEq A] [DecidableEq E] {k n L : ℕ}

def encodingIso (s : Setup T k n L) : ReferenceIsometry T (Label k T × Receivers k T) where
  matrix := encoding s.read.η
  isometry := by rw [encoding_gram, Matrix.trace_mul_comm, s.read.normalized, one_smul]

set_option synthInstance.maxSize 4096 in
def zeroArm (s : Setup T k n L) (E : Type) [Fintype E] [DecidableEq E] :
    Arm (T × EarlyInput n T) (Output k n T E) (Receivers k T) T (T × LateOutput n T E)
      (MemoryA₀ k n T) (MemoryB₀ k n T) :=
  zeroFrame (Visible n T) (LateOutput n T E) (encodingIso s) (arrange k T T)

theorem zero_selected (s : Setup T k n L) (U : Matrix (T × A) T ℂ) (a : Words (k+1) A)
    (x y : T) (l : Label k T) (u : Words k T) :
    (chooseReceiver k (powerSlice U a) * (encodingIso s).matrix) (x,l,u) y =
      unusedVector U s.read.η (l,wordPair u (a ∘ l.1.succAbove)) * U (x,a l.1) y := by
  rw [choose_powerSlice, row_mul, encodingIso]
  dsimp only
  rw [selected_encoding]
  simp [chosenRow, Matrix.mul_apply, single, ite_mul]

theorem zero_entry (s : Setup T k n L) (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ)
    (x y : T) (i : A) (w : Unused k T (T × A)) (j : E) (v : Late n T E) (u : Early n T E) :
    zeroBranch n s.read U V (((x,i),w),(j,v),u) y =
      unusedVector U s.read.η w * (earlyVector n V u * lateVector n V v) *
        (slice V j * slice U i) x y := by
  rw [zeroBranch, Matrix.mul_apply]
  simp [witness, programs_entry, Fintype.sum_prod_type, single,
    ite_mul, mul_ite, zeroOrder_entry]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem zero_private (s : Setup T k n L) (U : Matrix (T × A) T ℂ)
    (V : Matrix (T × E) T ℂ) (a : Words (k+1) A) (e : Words n E) :
    (zeroArm s E).fill (powerSlice U a) (liveRun n V) * single T (sample V e) =
      (zeroBranch n s.read U V).submatrix (jointRow a e) id := by
  ext ⟨⟨x,l,u⟩,⟨j,v⟩,w⟩ y
  rw [zeroArm, zeroFrame_fill, Matrix.submatrix_apply]
  change (((liveRun n V ⊗ₖ (1 : Matrix (Unused k T T) (Unused k T T) ℂ)) *
    (chooseReceiver k (powerSlice U a) * (encodingIso s).matrix)) ((x,j,v),l,u) y *
    earlyVector n V (joinWords _ T E (w,e))) =
    zeroBranch n s.read U V (((x,a l.1),l,wordPair u (a ∘ l.1.succAbove)),(j,v),
      joinWords _ T E (w,e)) y
  rw [zero_entry, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, liveRun_entry, Matrix.one_apply, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, zero_selected]
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [slice_apply]
  ring

end

end QuantumSwitch.Accuracy.TwoSided.Routing
