import QuantumSwitch.Channels.Parallel
import QuantumSwitch.Stinespring.Yoshida.Permutation
import QuantumSwitch.Stinespring.Yoshida.Record

/-!
# Controlled permutations around ordinary parallel queries

The circuit applies a controlled inverse permutation on the input,
uses the unknown channel on all wires, and applies the matching forward
permutation to the visible outputs. This section proves the move-permutation
identity for the whole Kraus string, including all off-diagonal terms of
the coherent permutation register. The discarded physical environments
are never accessible to the circuit.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires

noncomputable section

variable {n : ℕ} {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

/-- Produce the uniform register and apply its inverse permutation to input wires. -/
def startIso (A : Type) [Fintype A] [DecidableEq A] (n : ℕ) :
    ReferenceIsometry (Words n A) (Words n A × Perm n) :=
  (ReferenceIsometry.ofEquiv (Equiv.prodComm (Perm n) (Words n A))).comp
    (coherentIso (fun g : Perm n => ReferenceIsometry.ofEquiv (permute A g).symm))

theorem start_entry (g : Perm n) (u x : Words n A) :
    (startIso A n).matrix (u,g) x =
      if u = x ∘ g then uniformAmp (Perm n) else 0 := by
  unfold startIso
  change ((ReferenceIsometry.ofEquiv (Equiv.prodComm (Perm n) (Words n A))).matrix *
    (coherent (fun g : Perm n => (ReferenceIsometry.ofEquiv (permute A g).symm).matrix))) (u,g) x = _
  rw [rewire_mul_apply]
  by_cases h : u = x ∘ g <;> simp [permute_symm, ReferenceIsometry.ofEquiv_matrix_apply, h]

/-- Restore the system wires and move the permutation register to the front. -/
def restore (B : Type) (n : ℕ) : (Words n B × Perm n) ≃ (Perm n × Words n B) where
  toFun | (u,g) => (g,permute B g u)
  invFun | (g,v) => ((permute B g).symm v,g)
  left_inv := by rintro ⟨u,g⟩; simp
  right_inv := by rintro ⟨g,v⟩; simp

/-- The physical query block in word coordinates. -/
def labeled (Φ : Channel A B) (n : ℕ) : Channel (Words n A) (Perm n × Words n B) :=
  (Channel.reindex (restore B n)).comp
    (((Words.parallel Φ n).prod (Channel.idChannel (Perm n))).comp
      (Channel.ofReferenceIsometry (startIso A n)))

/-- One branch for each discarded Kraus string. -/
def branch (K : E → Matrix B A ℂ) (e : Words n E) :
    Matrix (Perm n × Words n B) (Words n A) ℂ :=
  (ReferenceIsometry.ofEquiv (restore B n)).matrix *
    (keep (Perm n) (Words.tensor (K ∘ e)) * (startIso A n).matrix)

omit [Fintype E] [DecidableEq E] in
/-- Moving the forward system permutation through a product of isometries
moves its inverse onto the discarded environment. -/
theorem move_permutation (K : E → Matrix B A ℂ) (e : Words n E) :
    branch K e =
      coherent (fun g : Perm n => Words.tensor (K ∘ e ∘ g.symm)) := by
  ext ⟨g,u⟩ x
  rw [branch, rewire_mul_apply, coherent_entry]
  change (keep (Perm n) (Words.tensor (K ∘ e)) * (startIso A n).matrix)
    (u ∘ g,g) x = _
  rw [keep_mul_apply, Finset.sum_eq_single (x ∘ g)]
  · rw [start_entry, ite_eq_left rfl, mul_comm]
    congr 1
    rw [Words.tensor_entry, Words.tensor_entry]
    refine Fintype.prod_equiv g _ _ fun i => ?_
    simp
  · intro y _ hy
    rw [start_entry, ite_eq_right hy, mul_zero]
  · simp

omit [DecidableEq E] in
theorem labeled_kraus (Φ : Channel A B) (K : E → Matrix B A ℂ)
    (hK : Φ.map = MatrixMap.ofKraus K) (n : ℕ) :
    (labeled Φ n).map = MatrixMap.ofKraus (fun e : Words n E => branch K e) := by
  have hpre : ∀ X, (Channel.ofReferenceIsometry (startIso A n)).map X =
      (startIso A n).matrix * X * (startIso A n).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply (startIso A n)
  have hpost : ∀ X, (Channel.reindex (restore B n)).map X =
      (ReferenceIsometry.ofEquiv (restore B n)).matrix * X *
        (ReferenceIsometry.ofEquiv (restore B n)).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply (ReferenceIsometry.ofEquiv (restore B n))
  exact post_isometry
    (pre_isometry hpre (prod_id_ofKraus (Perm n) _ (Words.parallel_kraus Φ hK n))) hpost

/-- Expansion of the product isometry, with the environments listed first. -/
def expanded (K : E → Matrix B A ℂ) (n : ℕ) :
    Matrix (Words n E × Words n B) (Words n A) ℂ :=
  Matrix.of fun p x => Words.tensor (K ∘ p.1) p.2 x

theorem perm_left (g : Perm n) (X : CMatrix (Words n E)) (x y : Words n E) :
    (op (permutations E n) g * X) x y = X (x ∘ g) y :=
  rewire_mul_apply (permute E g) X x y

theorem perm_right (g : Perm n) (X : CMatrix (Words n E)) (x y : Words n E) :
    (X * op (permutations E n) g) x y = X x (y ∘ g.symm) := by
  have h := congrArg star (perm_left g⁻¹ Xᴴ y x)
  change (op (permutations E n) g⁻¹ * Xᴴ)ᴴ x y = Xᴴᴴ x (y ∘ g.symm) at h
  rwa [op_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h

theorem record_expanded (X : CMatrix (Words n E)) (g h : Perm n) :
    (record (permutations E n)).map X g h =
      (Fintype.card (Perm n) : ℂ)⁻¹ * ∑ e, X (e ∘ g.symm) (e ∘ h.symm) := by
  rw [record_entry, ← Matrix.trace_mul_cycle, ← op_inv]
  congr 1
  change (∑ e, (op (permutations E n) g⁻¹ * X * op (permutations E n) h) e e) = _
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [perm_right, perm_left]
  rfl

/-- The complete physical output is the complementary record on the
environment, correlated with the visible parallel channel output. -/
theorem labeled_eq_record (Φ : Channel A B) (K : E → Matrix B A ℂ)
    (hK : Φ.map = MatrixMap.ofKraus K) (n : ℕ) (X : CMatrix (Words n A)) :
    (labeled Φ n).map X =
      ((record (permutations E n)).prod (Channel.idChannel (Words n B))).map
        (expanded K n * X * (expanded K n)ᴴ) := by
  rw [labeled_kraus Φ K hK n]
  ext ⟨g,u⟩ ⟨h,v⟩
  rw [prod_id_entry, record_expanded, Finset.mul_sum]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [move_permutation, coherent_sandwich]
  rfl

end

end QuantumSwitch.Yoshida
