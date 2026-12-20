import Paper.Exact.Orders
import QuantumSwitch.Channels.CodeSwitch
import QIT.Classical.Bridge

/-!
# Recovering the complete binary switch on two permutation controls

Identity calls at other positions each have just one Kraus label. The two
nontrivial labels are shared across the two orders, also in the mixed block.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Paper.Orders

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def controlCode (n : ℕ) : ReferenceIsometry (Fin 2) (Control n) :=
  ReferenceIsometry.ofInjective _ (orderPair_injective n)

@[simp] theorem code_entry (π : Control n) (c : Fin 2) :
    (controlCode n).matrix π c = if π = orderPair n c then 1 else 0 := rfl

omit [Fintype T] in
theorem keep_entry (π : Control n) (c : Fin 2) (x y : T) :
    Wires.keep T (controlCode n).matrix (π,x) (c,y) =
      if x = y then (if π = orderPair n c then 1 else 0) else 0 := by
  rw [Wires.keep_apply, code_entry]

theorem keep_selected (n : ℕ) (U V : CMatrix T) :
    (labels n).controlled (pair U V) * Wires.keep T (controlCode n).matrix =
      Wires.keep T (controlCode n).matrix * switchOp U V := by
  ext ⟨π,x⟩ ⟨c,y⟩
  rw [Wires.keep_mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, keep_entry, code_entry,
    switchOp, QuantumSwitch.Orders.Enumeration.controlled, Matrix.of_apply]
  by_cases h : π = orderPair n c
  · subst π
    simp [ite_mul, mul_ite, selected_product]
  · simp [ite_mul, mul_ite, h]

def channelPair (A B : Channel T T) : Label n → Channel T T
  | none => A
  | some none => B
  | some (some _) => Channel.idChannel T

def indexPair (I : Type) : Label n → Type
  | none => I
  | some none => I
  | some (some _) => Unit

instance finite_pair {I : Type} [Fintype I] : ∀ i : Label n, Fintype (indexPair I i)
  | none => inferInstanceAs (Fintype I)
  | some none => inferInstanceAs (Fintype I)
  | some (some _) => inferInstanceAs (Fintype Unit)

def pairEquiv (I : Type) (n : ℕ) :
    (∀ i : Label n, indexPair I i) ≃ I × I where
  toFun f := (f none, f (some none))
  invFun x
    | none => x.1
    | some none => x.2
    | some (some _) => ()
  left_inv f := by
    funext i
    rcases i with (_|(_|j))
    · rfl
    · rfl
    · change () = (f (other j) : Unit)
      exact Subsingleton.elim _ _
  right_inv _ := rfl

def matrixPair (K H : (T × T) → CMatrix T) :
    ∀ i : Label n, indexPair (T × T) i → CMatrix T
  | none => K
  | some none => H
  | some (some _) => fun _ => 1

variable [Nonempty T]

theorem selected_map (n : ℕ) (A B : Channel T T) :
    ((labels n).manySwitch (channelPair A B)).map =
      MatrixMap.ofKraus (fun ij : (T × T) × (T × T) =>
        (labels n).controlled (pair (A.kraus ij.1) (B.kraus ij.2))) := by
  have h : ∀ i : Label n, (channelPair A B i).map =
      MatrixMap.ofKraus (matrixPair A.kraus B.kraus i) := by
    rintro (_|(_|j))
    · exact A.map_eq_ofKraus
    · exact B.map_eq_ofKraus
    · rfl
  rw [(labels n).map_manySwitch _ _ h]
  apply LinearMap.ext
  intro ρ
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
  apply Fintype.sum_equiv (pairEquiv (T × T) n)
  intro k
  have e : (fun i => matrixPair A.kraus B.kraus i (k i)) =
      pair (n := n) (A.kraus (k none)) (B.kraus (k (some none))) := by
    funext i
    rcases i with (_|(_|j)) <;> rfl
  rw [e]
  rfl

def encodeControl (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] :=
  (Code.encode (controlCode n)).prod (Channel.idChannel T)

def decodeControl (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] :=
  (Code.decode (controlCode n) (QIT.Classical.basisState 0)).prod (Channel.idChannel T)

theorem embed_pair (n : ℕ) (A B : Channel T T) :
    ((labels n).manySwitch (channelPair A B)).comp (encodeControl n T) =
      (encodeControl n T).comp (qSwitch A B) := by
  apply Wires.channel_eq_of_map_eq
  have h : ∀ X, (encodeControl n T).map X =
      Wires.keep T (controlCode n).matrix * X * (Wires.keep T (controlCode n).matrix)ᴴ :=
    Wires.prod_id_isometry T _
  rw [Wires.pre_isometry h (selected_map n A B),
    Wires.post_isometry (qSwitch_map_eq_ofKraus A B A.map_eq_ofKraus B.map_eq_ofKraus) h]
  simp_rw [keep_selected]

theorem recover_pair (n : ℕ) (A B : Channel T T) :
    (decodeControl n T).comp (((labels n).manySwitch (channelPair A B)).comp (encodeControl n T)) =
      qSwitch A B := by
  rw [embed_pair]
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro ρ
  let X := (qSwitch A B).map ρ
  let D := Code.decode (controlCode n) (QIT.Classical.basisState 0)
  change Circuit.extend T D.map (Circuit.extend T (Code.encode (controlCode n)).map X) = X
  rw [← LinearMap.comp_apply, ← Circuit.extend_comp]
  have e : D.map.comp (Code.encode (controlCode n)).map = (Channel.idChannel (Fin 2)).map := by
    apply LinearMap.ext
    intro Y
    rw [LinearMap.comp_apply, Circuit.id_apply]
    exact Code.decode_encode _ _ _
  rw [e]
  ext x y
  rw [Circuit.extend_apply, Circuit.id_apply]
  rfl

end QuantumSwitch.Paper.Orders
