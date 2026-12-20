import QuantumSwitch.Channels.WireMaps
import QIT.Util.TensorPower

/-!
# Matrix tensor products indexed by the positions of a word

Parallel queries and routing are expressed on functions out of Fin n.
The equivalence with QIT's recursive tensor powers is explicit. The
factorization works equally for different rectangular matrices at each site.
-/

namespace QuantumSwitch

open QIT Matrix

noncomputable section

abbrev Words (n : ℕ) (A : Type) := Fin n → A

namespace Words

variable {n : ℕ} {A B C : Type}

/-- A rectangular tensor product in slot order. -/
def tensor (K : Fin n → Matrix B A ℂ) : Matrix (Words n B) (Words n A) ℂ :=
  Matrix.of fun y x => ∏ j, K j (y j) (x j)

@[simp] theorem tensor_entry (K : Fin n → Matrix B A ℂ) (y : Words n B) (x : Words n A) :
    tensor K y x = ∏ j, K j (y j) (x j) := rfl

theorem tensor_adjoint (K : Fin n → Matrix B A ℂ) :
    (tensor K)ᴴ = tensor (fun i => (K i)ᴴ) := by
  ext x y
  simp [Matrix.conjTranspose_apply]

theorem tensor_mul [Fintype B] (K : Fin n → Matrix C B ℂ) (L : Fin n → Matrix B A ℂ) :
    tensor K * tensor L = tensor (fun i => K i * L i) := by
  ext x y
  simp only [tensor_entry, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensor_one (n : ℕ) (A : Type) [DecidableEq A] :
    tensor (fun _ : Fin n => (1 : CMatrix A)) = 1 := by
  ext x y
  simp only [tensor_entry, Matrix.one_apply, Finset.prod_boole,
    funext_iff, Finset.mem_univ, true_implies]

theorem tensor_smul (z : Fin n → ℂ) (K : Fin n → Matrix B A ℂ) :
    tensor (fun i => z i • K i) = (∏ i, z i) • tensor K := by
  ext y x
  simp [Finset.prod_mul_distrib]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A product of possibly different isometries. -/
def tensorIso (V : Fin n → ReferenceIsometry A B) :
    ReferenceIsometry (Words n A) (Words n B) where
  matrix := tensor (fun i => (V i).matrix)
  isometry := by
    rw [tensor_adjoint, tensor_mul]
    simp_rw [ReferenceIsometry.isometry]
    exact tensor_one n A

/-- The mixed input on a bank of n independent wires. -/
def productState (ρ : State A) (n : ℕ) : State (Words n A) :=
  (ρ.tensorPower n).reindex (tensorPowerEquiv n)

theorem productState_entry (ρ : State A) (n : ℕ) (x y : Words n A) :
    (productState ρ n).matrix x y = ∏ j, ρ.matrix (x j) (y j) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    rfl
  | succ n ih =>
    change ρ.matrix (x 0) (y 0) *
      (productState ρ n).matrix (Fin.tail x) (Fin.tail y) = _
    rw [ih, Fin.prod_univ_succ]
    rfl

theorem productState_matrix (ρ : State A) (n : ℕ) :
    (productState ρ n).matrix = tensor (fun _ : Fin n => ρ.matrix) := by
  ext x y
  exact productState_entry ρ n x y

/-- Relabeling a unitary or isometry power recovers the word product. -/
theorem tensorPower_entry (V : ReferenceIsometry A B) (n : ℕ)
    (y : Words n B) (x : Words n A) :
    (V.tensorPower n).matrix ((tensorPowerEquiv n).symm y) ((tensorPowerEquiv n).symm x) =
      ∏ j, V.matrix (y j) (x j) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    rfl
  | succ n ih =>
    change V.matrix (y 0) (x 0) *
      (V.tensorPower n).matrix ((tensorPowerEquiv n).symm (Fin.tail y))
        ((tensorPowerEquiv n).symm (Fin.tail x)) = _
    rw [ih, Fin.prod_univ_succ]
    rfl

/-- Matrix element criterion for equality of physical channels. -/
theorem channel_eq_on_units {F G : Channel A B}
    (h : ∀ x y, F.map (Matrix.single x y 1) = G.map (Matrix.single x y 1)) : F = G := by
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single F.map X, MatrixMap.map_eq_sum_single G.map X]
  simp_rw [h]

end Words

end

end QuantumSwitch
