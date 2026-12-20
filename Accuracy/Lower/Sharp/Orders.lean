import Accuracy.Lower.Sharp.Action

/-!
# The ordered history matrices in (qubit-orders)

A mark at the current physical time can be the first of the two marks
only when its name has the first label. The second mark then ranges over
the complementary labels in the remaining subtree. The instrument's
classical outcome is retained as a direct-sum index.
-/

open Matrix QIT
open scoped Kronecker Classical
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

def singleMark {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}
    (t : Plan c) (A : S → Bool) (e : Bool) : CMatrix t.env :=
  match t with
  | .finish _ _ _ => 0
  | .query s _ _ child =>
    if A s then
      singleMark child A e ⊗ₖ (1 : Op) + (1 : CMatrix child.env) ⊗ₖ markOp e
    else singleMark child A e ⊗ₖ (1 : Op)
  | @Plan.branch _ _ X _ _ _ _ Z _ _ _ _ child =>
    blockDiagonal' (fun i => singleMark (child i) A e ⊗ₖ (1 : CMatrix (X × Z i)))

def ordered {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}
    (t : Plan c) (A : S → Bool) (e : Bool) : CMatrix t.env :=
  match t with
  | .finish _ _ _ => 0
  | .query s _ _ child =>
    if A s then
      ordered child A e ⊗ₖ (1 : Op) + singleMark child (other A) e ⊗ₖ markOp e
    else ordered child A e ⊗ₖ (1 : Op)
  | @Plan.branch _ _ X _ _ _ _ Z _ _ _ _ child =>
    blockDiagonal' (fun i => ordered (child i) A e ⊗ₖ (1 : CMatrix (X × Z i)))

theorem singleMark_adjoint (t : Plan c) (A : S → Bool) (e : Bool) :
    (singleMark t A e)ᴴ = singleMark t A (!e) := by
  induction t with
  | finish D U hu => simp [singleMark]
  | query s hs R child ih =>
    cases h : A s <;> simp [singleMark, h, ih, markOp_adjoint, Matrix.conjTranspose_kronecker]
  | branch M U hu child ih =>
    simp [singleMark, ih, Matrix.conjTranspose_kronecker]

theorem ordered_adjoint (t : Plan c) (A : S → Bool) (e : Bool) :
    (ordered t A e)ᴴ = ordered t A (!e) := by
  induction t with
  | finish D U hu => simp [ordered]
  | query s hs R child ih =>
    cases h : A s <;> simp [ordered, h, ih, markOp_adjoint, singleMark_adjoint,
      Matrix.conjTranspose_kronecker]
  | branch M U hu child ih =>
    simp [ordered, ih, Matrix.conjTranspose_kronecker]

theorem singleMark_acts (t : Plan c) (A : S → Bool) (e : Bool) (W : Families S) :
    Acts (singleMark t A e) (t.base W) (t.once A e W) := by
  induction t with
  | finish D U hu => exact acts_zero U
  | query s hs R child ih =>
    rw [singleMark, Plan.base, Plan.once]
    cases h : A s
    · exact ih.join (acts_id _)
    · exact (ih.join (acts_id _)).add ((acts_id _).join (markOp_acts e R (W s)))
  | branch M U hu child ih =>
    exact acts_direct _ (fun i => joinK ((child i).base W) (U i))
      (fun i => joinK ((child i).once A e W) (U i)) (fun i => (ih i).join (acts_id _))

theorem ordered_acts (t : Plan c) (A : S → Bool) (e : Bool) (W : Families S) :
    Acts (ordered t A e) (t.base W) (t.twice A e W) := by
  induction t with
  | finish D U hu => exact acts_zero U
  | query s hs R child ih =>
    rw [ordered, Plan.base, Plan.twice]
    cases h : A s
    · exact ih.join (acts_id _)
    · exact (ih.join (acts_id _)).add
        ((singleMark_acts child (other A) e W).join (markOp_acts e R (W s)))
  | branch M U hu child ih =>
    exact acts_direct _ (fun i => joinK ((child i).base W) (U i))
      (fun i => joinK ((child i).twice A e W) (U i)) (fun i => (ih i).join (acts_id _))

end QuantumSwitch.Accuracy.Lower.Sharp
