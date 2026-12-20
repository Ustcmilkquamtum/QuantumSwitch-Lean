import Accuracy.Lower.Rare.Causal
import Paper.Lower.Environment.Embedding
import Paper.Lower.Reverse.Replacement
import QuantumSwitch.Haar.ChannelCost

/-!
# The three private alternatives

The two extra private coordinates always have dimension k. At a
replacement they store the input and a Bell half. At a clean emission
they contain the embedded Kraus index and a fixed unused coordinate.
Indexing the different outcomes this way only adds zero Kraus operators.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair innerStep bell)
open QuantumSwitch.Paper.Lower
open scoped ComplexConjugate

abbrev Flag := Option Bool
def idle : Flag := none
def clean : Flag := some false
def replace : Flag := some true

abbrev Emission (k : ℕ) := Flag × Pair k
abbrev Columns (k r : ℕ) := Haar.StiefelArray (Fin k) (Fin r)

def active (k : ℕ) (e : Emission k) : Bool := e.1.isSome

def choices (k : ℕ) [NeZero k] : Emission k := (idle,0,0)

structure Noise (k r : ℕ) where
  η : Probability
  index : Fin r ↪ Fin k

variable {k r : ℕ}

theorem block_iso (W : Columns k r) (hw : Wᴴ * W = 1) :
    innerStep (T := .dim k) (Haar.opBlock W) (Haar.opBlock W) = 1 := by
  ext x y
  have he := congrArg (fun M : CMatrix (Fin k) => M x y) hw
  simpa only [innerStep,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type_right,
    Matrix.conjTranspose_apply,Haar.opBlock,Matrix.of_apply] using he

private theorem scalar_inner {T : Register} {I : Type} [Fintype I] (A : I → CMatrix T)
    (u : ℝ) :
    innerStep (T := T) (fun i => (u : ℂ) • A i) (fun i => (u : ℂ) • A i) =
      ((u^2 : ℝ) : ℂ) • innerStep A A := by
  simp only [innerStep,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    ← starRingEnd_apply,Complex.conj_ofReal,Complex.ofReal_mul,sq,smul_smul,Finset.smul_sum]

namespace Noise

variable [NeZero k] (N : Noise k r)

def codeIndex : Fin r ↪ Pair k where
  toFun i := (N.index i,0)
  inj' _ _ h := N.index.injective (congrArg Prod.fst h)

def embedding : Fin r ↪ Emission k where
  toFun i := (clean,N.codeIndex i)
  inj' _ _ h := N.codeIndex.injective (congrArg Prod.snd h)

def operation (W : Columns k r) (e : Emission k) : CMatrix (Fin k) :=
  match e.1 with
  | none => if e.2 = (0,0) then 1 else 0
  | some false => (N.η.a : ℂ) • Environment.embed N.codeIndex (Haar.opBlock W) e.2
  | some true => (N.η.root : ℂ) • Reverse.replaced (.dim k) e.2

theorem clean_op (W : Columns k r) (i : Fin r) :
    N.operation W (N.embedding i) = (N.η.a : ℂ) • Haar.opBlock W i := by
  change (N.η.a : ℂ) • Environment.embed N.codeIndex _ (N.codeIndex i) = _
  rw [Environment.embed_in]

theorem clean_off (W : Columns k r) {e : Emission k} (h : e.1 = clean)
    (he : e ∉ Set.range N.embedding) : N.operation W e = 0 := by
  have ht (i : Fin r) : e.2 ≠ N.codeIndex i := fun hi => he ⟨i,Prod.ext h.symm hi.symm⟩
  rw [operation,h,clean]
  simp [Environment.embed_zero _ _ ht]

theorem replace_op (W : Columns k r) (x y : Fin k) :
    N.operation W (replace,x,y) =
      (N.η.root : ℂ) • (bell k • Matrix.single y x (1 : ℂ)) := by
  change (N.η.root : ℂ) • Reverse.replaced (.dim k) (x,y) = _
  rw [Reverse.replaced_eq]
  simp [Register.dim,bell]

theorem active_iso (W : Columns k r) (hw : Wᴴ * W = 1) :
    innerStep (T := .dim k) (fun p => N.operation W (replace,p))
        (fun p => N.operation W (replace,p)) +
      innerStep (T := .dim k) (fun p => N.operation W (clean,p))
        (fun p => N.operation W (clean,p)) = 1 := by
  let D := Reverse.replaced (.dim k)
  let F := Environment.embed N.codeIndex (Haar.opBlock W)
  change innerStep (T := .dim k) (fun i => (N.η.root : ℂ) • D i)
      (fun i => (N.η.root : ℂ) • D i) +
    innerStep (T := .dim k) (fun i => (N.η.a : ℂ) • F i)
      (fun i => (N.η.a : ℂ) • F i) = _
  rw [scalar_inner D,scalar_inner (T := .dim k) F,N.η.root_sq,N.η.a_sq]
  unfold D F
  rw [Reverse.replaced_iso,Environment.embed_inner,block_iso W hw,← add_smul,
    ← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_smul]

def branches (W : Columns k r) (hw : Wᴴ * W = 1) : Branches k (Emission k) where
  active := active k
  op := N.operation W
  iso z := by
    rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
    cases z
    · simp [active,operation,apply_ite Matrix.conjTranspose]
    · simp only [active,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
        ite_false,ite_true,Finset.sum_const_zero,zero_add]
      exact N.active_iso W hw

end Noise
end QuantumSwitch.Accuracy.Lower.Rare
