import QuantumSwitch.Stinespring.Resources.Flags
import QuantumSwitch.Channels.Control

/-!
# The two routed banks at fixed hidden dilation

The preprocessing acts coherently on the flag word. It uses only the
known bank. After the parallel slot, undoing the routing produces a
tensor product of the desired data operation and an auxiliary operation
depending only on the weight.
-/

namespace QuantumSwitch.Resource

open QIT Matrix Wires

noncomputable section

abbrev Pair (n : ℕ) (D : Type) := Words n D × Words n D

abbrev Memory (n : ℕ) (Z : Type) := Flags n × Words n Z

def toSlot (n : ℕ) (T Z : Type) :
    (Flags n × Words n T × Words n Z) ≃ (Words n T × Memory n Z) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def restore (n : ℕ) (Z : Type) :
    (Words n Z × Memory n Z) ≃ (Flags n × Pair n Z) where
  toFun p := (p.2.1,(route Z p.2.1).symm (p.1,p.2.2))
  invFun p := ((route Z p.1 p.2).1,p.1,(route Z p.1 p.2).2)
  left_inv := by rintro ⟨u,x,w⟩; simp
  right_inv := by rintro ⟨x,z⟩; simp

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (V₀ V : ReferenceIsometry T Z) {n : ℕ}

private def branch (x : Flags n) : ReferenceIsometry (Pair n T) (Words n T × Words n Z) :=
  ((⟨1, by simp⟩ : ReferenceIsometry (Words n T) (Words n T)).prod (power V₀ n)).comp
    (ReferenceIsometry.ofEquiv (route T x))

private theorem branch_entry (x : Flags n) (a : Words n T) (b : Words n Z) (t : Pair n T) :
    (branch V₀ x).matrix (a,b) t =
      if a = (route T x t).1 then (power V₀ n).matrix b (route T x t).2 else 0 := by
  change (Matrix.kronecker (1 : CMatrix (Words n T)) (power V₀ n).matrix *
    (ReferenceIsometry.ofEquiv (route T x)).matrix) (a,b) t = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (route T x t)]
  · simp [ReferenceIsometry.ofEquiv_matrix_apply, Matrix.kronecker, Matrix.one_apply, ite_mul]
  · intro i _ hi
    simp [ReferenceIsometry.ofEquiv_matrix_apply, hi]
  · simp

def prepareIso (n : ℕ) : ReferenceIsometry (Pair n T) (Words n T × Memory n Z) :=
  (ReferenceIsometry.ofEquiv (toSlot n T Z)).comp (coherentIso (branch V₀))

theorem prepare_entry (x : Flags n) (a : Words n T) (b : Words n Z) (t : Pair n T) :
    (prepareIso V₀ n).matrix (a,x,b) t =
      if a = (route T x t).1 then
        uniformAmp (Flags n) * (power V₀ n).matrix b (route T x t).2 else 0 := by
  change ((ReferenceIsometry.ofEquiv (toSlot n T Z)).matrix *
    coherent (fun x : Flags n => (branch V₀ x).matrix)) (a,x,b) t = _
  rw [rewire_mul_apply]
  change uniformAmp (Flags n) * (branch V₀ x).matrix (a,b) t = _
  rw [branch_entry, mul_ite, mul_zero]

def outputOp (x : Flags n) : Matrix (Pair n Z) (Pair n T) ℂ :=
  Matrix.kronecker (data V₀ V x).matrix (auxiliary V₀ V x).matrix

theorem route_power (n : ℕ) :
    (ReferenceIsometry.ofEquiv (restore n Z)).matrix *
      (keep (Memory n Z) (power V n).matrix * (prepareIso V₀ n).matrix) =
      coherent (fun x => outputOp V₀ V x) := by
  ext ⟨x,z⟩ t
  rw [rewire_mul_apply, coherent_entry]
  change (keep (Memory n Z) (power V n).matrix * (prepareIso V₀ n).matrix)
    ((route Z x z).1,x,(route Z x z).2) t =
    uniformAmp (Flags n) * ((data V₀ V x).matrix z.1 t.1 * (auxiliary V₀ V x).matrix z.2 t.2)
  rw [keep_mul_apply, Finset.sum_eq_single (route T x t).1]
  · rw [prepare_entry, ite_eq_left rfl, mul_left_comm, routed_entry]
  · intro k _ hk
    rw [prepare_entry, ite_eq_right hk, mul_zero]
  · simp

theorem routed_map (X : CMatrix (Pair n T)) :
    (Channel.reindex (restore n Z)).map
      (((Channel.ofReferenceIsometry (power V n)).prod (Channel.idChannel (Memory n Z))).map
        ((Channel.ofReferenceIsometry (prepareIso V₀ n)).map X)) =
    coherent (fun x => outputOp V₀ V x) * X * (coherent (fun x => outputOp V₀ V x))ᴴ := by
  rw [← route_power, prod_id_isometry]
  change MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv (restore n Z))
    (keep (Memory n Z) (power V n).matrix *
      MatrixMap.ofReferenceIsometry (prepareIso V₀ n) X *
      (keep (Memory n Z) (power V n).matrix)ᴴ) = _
  simp only [MatrixMap.ofReferenceIsometry_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end

end QuantumSwitch.Resource
