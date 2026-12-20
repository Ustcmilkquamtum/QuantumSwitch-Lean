import QuantumSwitch.Stinespring.Applications.Petz.OneCall

/-!
# Exactly one ordinary query is necessary for recovery

At fixed N, a single physical state lies on the required support for
both choices of the auxiliary unitary. The two recovered states have
orthogonal supports. An empty-inventory circuit cannot distinguish the
two boxes because it never calls them.
-/

namespace QuantumSwitch.Petz

open QIT Matrix Wires
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

theorem right_support (ω : State T) : ω.matrix * support ω = ω.matrix := by
  have hp : (support ω).IsHermitian := psdInvSqrt_support_isHermitian ω.pos
  simpa only [Matrix.conjTranspose_mul, hp.eq, ω.pos.isHermitian.eq] using
    congrArg Matrix.conjTranspose (support_mul ω)

theorem product_supported (ω : State T) (ρ : State H) : supported ω (ω.prod ρ).matrix := by
  change ((support ω ⊗ₖ (1 : CMatrix H)) * (ω.matrix ⊗ₖ ρ.matrix) *
    (support ω ⊗ₖ (1 : CMatrix H))) = ω.matrix ⊗ₖ ρ.matrix
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, support_mul,
    right_support, Matrix.one_mul, Matrix.mul_one]

theorem involution (e : Equiv.Perm H) (h : Function.Involutive e) :
    (ReferenceIsometry.ofEquiv e).matrix.IsHermitian := by
  ext i j
  have he : j = e i ↔ i = e j :=
    ⟨fun hj => by rw [hj, h], fun hi => by rw [hi, h]⟩
  rw [Matrix.conjTranspose_apply, ReferenceIsometry.ofEquiv_matrix_apply,
    ReferenceIsometry.ofEquiv_matrix_apply]
  by_cases h₀ : i = e j <;> simp [he, h₀, h j]

theorem permutes (e : Equiv.Perm H) (i : H) :
    conjugate (ReferenceIsometry.ofEquiv e) (basis i).matrix = (basis (e i)).matrix := by
  rw [← unitary_map]
  change (Channel.reindex e).map (basis i).matrix = _
  rw [reindex_map, basis_matrix, basis_matrix]
  ext j k
  simp [Matrix.single_apply, Equiv.eq_symm_apply]

def witness (x : T) (N : Channel T T) : State (T × Fin 2) :=
  (N.applyState (basis x)).prod (basis 0)

theorem witness_supported (x : T) (N : Channel T T) :
    supported (N.applyState (basis x)) (witness x N).matrix :=
  product_supported _ _

theorem witness_output (x : T) (N : Channel T T) (e : Equiv.Perm (Fin 2))
    (h : Function.Involutive e) :
    recovery (reference x (Fin 2)) (N.prod (Learning.unitary (ReferenceIsometry.ofEquiv e)))
        (witness x N).matrix =
      (basis x).matrix ⊗ₖ (basis (e 0)).matrix := by
  rw [recovery_self_adjoint _ _ _ (involution e h) (witness_supported x N),
    witness, State.partialTraceA_prod, permutes]

theorem orthogonal (x : T) :
    ((basis x).matrix ⊗ₖ (basis (0 : Fin 2)).matrix) *
      ((basis x).matrix ⊗ₖ (basis (1 : Fin 2)).matrix) = 0 := by
  rw [← Matrix.mul_kronecker_mul, basis_matrix 0, basis_matrix 1]
  simp [Matrix.single_mul_single_of_ne]

theorem distinct (x : T) :
    (basis x).matrix ⊗ₖ (basis (0 : Fin 2)).matrix ≠
      (basis x).matrix ⊗ₖ (basis (1 : Fin 2)).matrix := by
  intro he
  have hm := congrArg (fun Y => Y (x,0) (x,0)) he
  simp [basis_matrix] at hm

set_option maxHeartbeats 550000 in
theorem not_zero (x : T) (N : Channel T T)
    (C : Circuit (Oracle T (Fin 2)) (Wire T (Fin 2)) (Wire T (Fin 2)) ∅) :
    ¬ Implements x N C := by
  let e := Equiv.refl (Fin 2)
  let f := Equiv.swap (0 : Fin 2) 1
  have he : Function.Involutive e := fun _ => rfl
  have hf : Function.Involutive f := fun _ => Equiv.swap_apply_self _ _ _
  intro hc
  have hh (g : Equiv.Perm (Fin 2)) (hg : Function.Involutive g) :=
    (hc (ReferenceIsometry.ofEquiv g) (involution g hg) _ (witness_supported x N)).trans
      (witness_output x N g hg)
  have heq : (basis x).matrix ⊗ₖ (basis (e 0)).matrix =
      (basis x).matrix ⊗ₖ (basis (f 0)).matrix := by
    rw [← hh e he, ← hh f hf]
    exact DFunLike.congr_fun (C.run_congr (by simp)) _
  exact distinct x (by simpa only [e, f, Equiv.refl_apply, Equiv.swap_apply_left] using heq)

theorem exactly_one (x : T) :
    (∀ N : Channel T T, Implements x N (one (Fin 2) x)) ∧
    (∀ N : Channel T T, ∀ C : Circuit (Oracle T (Fin 2)) (Wire T (Fin 2)) (Wire T (Fin 2)) ∅,
      ¬ Implements x N C) :=
  ⟨one_implements x, not_zero x⟩

end

end QuantumSwitch.Petz
