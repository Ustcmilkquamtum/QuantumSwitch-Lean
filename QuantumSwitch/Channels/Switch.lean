import QIT.Core.Channel
import QuantumSwitch.Channels.KrausTransport

/-!
# The complete two-channel quantum switch

The output is a channel on both control and target, without restricting the
control state. Choi transport in each input gives Kraus independence. Both sides
of the off-diagonal block carry the same pair of labels.

Source: arXiv:2611.10615v5, Supplemental Material S1, and Accuracy Note, Eq. (1).
-/

namespace QuantumSwitch

open QIT Matrix

noncomputable section

universe u v w x y

variable {T : Type u}

/-- Control block in control-first order. -/
def controlBlock (X : CMatrix (Fin 2 × T)) (c d : Fin 2) : CMatrix T :=
  X.submatrix (Prod.mk c) (Prod.mk d)

@[simp] theorem controlBlock_apply (X : CMatrix (Fin 2 × T)) (c d : Fin 2) (x y : T) :
    controlBlock X c d x y = X (c,x) (d,y) := rfl

variable [Fintype T]

/-- The target operator in control sector c. -/
def orderedOp (A B : CMatrix T) (c : Fin 2) : CMatrix T :=
  if c = 0 then B * A else A * B

/-- The two orders use the same Kraus pair. -/
def switchOp (A B : CMatrix T) : CMatrix (Fin 2 × T) :=
  Matrix.of fun u v => if u.1 = v.1 then orderedOp A B u.1 u.2 v.2 else 0

@[simp] theorem switchOp_apply (A B : CMatrix T) (c c' : Fin 2) (x y : T) :
    switchOp A B (c,x) (c',y) =
      if c = c' then (if c = 0 then (B * A) x y else (A * B) x y) else 0 := by
  by_cases h : c = 0 <;> simp [switchOp, orderedOp, h]

theorem switchOp_block (A B : CMatrix T) (X : CMatrix (Fin 2 × T)) (c d : Fin 2) :
    controlBlock (switchOp A B * X * (switchOp A B)ᴴ) c d =
      orderedOp A B c * controlBlock X c d * (orderedOp A B d)ᴴ := by
  ext x y
  simp only [controlBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, switchOp, Matrix.of_apply]
  simp [ite_mul, apply_ite, Finset.sum_ite_irrel]

variable [DecidableEq T]

/-- The switched Kraus operator is linear separately in both inputs. -/
def switchOpLeft (B : CMatrix T) : MatrixMap T (Fin 2 × T) where
  toFun A := switchOp A B
  map_add' A A' := by
    ext ⟨c,x⟩ ⟨d,y⟩
    by_cases h : c = d
    · subst d
      by_cases hc : c = 0 <;> simp [hc, Matrix.mul_add, Matrix.add_mul]
    · simp [h]
  map_smul' z A := by
    ext ⟨c,x⟩ ⟨d,y⟩
    by_cases h : c = d
    · subst d
      by_cases hc : c = 0 <;> simp [hc]
    · simp [h]

def switchOpRight (A : CMatrix T) : MatrixMap T (Fin 2 × T) where
  toFun B := switchOp A B
  map_add' B B' := by
    ext ⟨c,x⟩ ⟨d,y⟩
    by_cases h : c = d
    · subst d
      by_cases hc : c = 0 <;> simp [hc, Matrix.mul_add, Matrix.add_mul]
    · simp [h]
  map_smul' z B := by
    ext ⟨c,x⟩ ⟨d,y⟩
    by_cases h : c = d
    · subst d
      by_cases hc : c = 0 <;> simp [hc]
    · simp [h]

variable {I : Type v} {J : Type w} {I' : Type x} {J' : Type y}
variable [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- Kraus form of the switch, before using trace preservation. -/
def switchMap (A : I → CMatrix T) (B : J → CMatrix T) : MatrixMap (Fin 2 × T) (Fin 2 × T) :=
  MatrixMap.ofKraus fun ij : I × J => switchOp (A ij.1) (B ij.2)

theorem switchMap_apply (A : I → CMatrix T) (B : J → CMatrix T)
    (X : CMatrix (Fin 2 × T)) :
    switchMap A B X = ∑ i, ∑ j, switchOp (A i) (B j) * X * (switchOp (A i) (B j))ᴴ := by
  exact Fintype.sum_prod_type (fun ij : I × J =>
    switchOp (A ij.1) (B ij.2) * X * (switchOp (A ij.1) (B ij.2))ᴴ)

/-- Kraus independence holds also for non-trace-preserving CP maps. -/
theorem switchMap_congr {A : I → CMatrix T} {B : J → CMatrix T}
    {A' : I' → CMatrix T} {B' : J' → CMatrix T}
    (hA : MatrixMap.ofKraus A = MatrixMap.ofKraus A')
    (hB : MatrixMap.ofKraus B = MatrixMap.ofKraus B') :
    switchMap A B = switchMap A' B' := by
  apply LinearMap.ext
  intro X
  calc
    switchMap A B X = switchMap A' B X := by
      rw [switchMap_apply, switchMap_apply, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      exact DFunLike.congr_fun (ofKraus_linear_congr (switchOpLeft (B j)) hA) X
    _ = switchMap A' B' X := by
      rw [switchMap_apply, switchMap_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact DFunLike.congr_fun (ofKraus_linear_congr (switchOpRight (A' i)) hB) X

theorem switchMap_block (A : I → CMatrix T) (B : J → CMatrix T)
    (X : CMatrix (Fin 2 × T)) (c d : Fin 2) :
    controlBlock (switchMap A B X) c d =
      ∑ i, ∑ j, orderedOp (A i) (B j) c * controlBlock X c d *
        (orderedOp (A i) (B j) d)ᴴ := by
  rw [switchMap_apply]
  simp_rw [← switchOp_block]
  ext x y
  simp only [controlBlock_apply, Matrix.sum_apply]

theorem switchMap_block_zero (A : I → CMatrix T) (B : J → CMatrix T)
    (X : CMatrix (Fin 2 × T)) :
    controlBlock (switchMap A B X) 0 0 =
      MatrixMap.ofKraus B (MatrixMap.ofKraus A (controlBlock X 0 0)) := by
  rw [switchMap_block, ← LinearMap.comp_apply, MatrixMap.ofKraus_comp_ofKraus]
  simp only [orderedOp, ite_true, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type]

theorem switchMap_block_one (A : I → CMatrix T) (B : J → CMatrix T)
    (X : CMatrix (Fin 2 × T)) :
    controlBlock (switchMap A B X) 1 1 =
      MatrixMap.ofKraus A (MatrixMap.ofKraus B (controlBlock X 1 1)) := by
  rw [switchMap_block, ← LinearMap.comp_apply, MatrixMap.ofKraus_comp_ofKraus, Finset.sum_comm]
  simp [orderedOp, MatrixMap.ofKraus, Fintype.sum_prod_type]

omit [DecidableEq T] in
theorem trace_control_blocks (X : CMatrix (Fin 2 × T)) :
    X.trace = (controlBlock X 0 0).trace + (controlBlock X 1 1).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem switchMap_tracePreserving {A : I → CMatrix T} {B : J → CMatrix T}
    (hA : MatrixMap.IsTracePreserving (MatrixMap.ofKraus A))
    (hB : MatrixMap.IsTracePreserving (MatrixMap.ofKraus B)) :
    MatrixMap.IsTracePreserving (switchMap A B) := by
  intro X
  rw [trace_control_blocks, switchMap_block_zero, switchMap_block_one,
    hB _, hA _, hA _, hB _, ← trace_control_blocks]

/-- A representative for constructing the channel. Its choice is immaterial
by the Kraus independence theorem. -/
private def chosenKraus (A : Channel T T) : T × T → CMatrix T :=
  Classical.choose (MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive)

private theorem chosenKraus_spec (A : Channel T T) :
    A.map = MatrixMap.ofKraus (chosenKraus A) :=
  Classical.choose_spec (MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive)

/-- The complete quantum switch, a CPTP channel on control × target. -/
def qSwitch (A B : Channel T T) : Channel (Fin 2 × T) (Fin 2 × T) where
  map := switchMap (chosenKraus A) (chosenKraus B)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := switchMap_tracePreserving
    (by rw [← chosenKraus_spec]; exact A.tracePreserving)
    (by rw [← chosenKraus_spec]; exact B.tracePreserving)
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

/-- Arbitrary Kraus families, including zero padding and nonminimal representations. -/
theorem qSwitch_map_eq_ofKraus (A B : Channel T T) {K : I → CMatrix T} {L : J → CMatrix T}
    (hA : A.map = MatrixMap.ofKraus K) (hB : B.map = MatrixMap.ofKraus L) :
    (qSwitch A B).map = MatrixMap.ofKraus (fun ij : I × J => switchOp (K ij.1) (L ij.2)) :=
  switchMap_congr ((chosenKraus_spec A).symm.trans hA) ((chosenKraus_spec B).symm.trans hB)

theorem qSwitch_block_zero (A B : Channel T T) (X : CMatrix (Fin 2 × T)) :
    controlBlock ((qSwitch A B).map X) 0 0 = B.map (A.map (controlBlock X 0 0)) := by
  rw [chosenKraus_spec A, chosenKraus_spec B]
  exact switchMap_block_zero (chosenKraus A) (chosenKraus B) X

theorem qSwitch_block_one (A B : Channel T T) (X : CMatrix (Fin 2 × T)) :
    controlBlock ((qSwitch A B).map X) 1 1 = A.map (B.map (controlBlock X 1 1)) := by
  rw [chosenKraus_spec A, chosenKraus_spec B]
  exact switchMap_block_one (chosenKraus A) (chosenKraus B) X

theorem qSwitch_block_zero_one (A B : Channel T T) {K : I → CMatrix T} {L : J → CMatrix T}
    (hA : A.map = MatrixMap.ofKraus K) (hB : B.map = MatrixMap.ofKraus L)
    (X : CMatrix (Fin 2 × T)) :
    controlBlock ((qSwitch A B).map X) 0 1 =
      ∑ i, ∑ j, L j * K i * controlBlock X 0 1 * (K i * L j)ᴴ := by
  have hmap : (qSwitch A B).map = switchMap K L := qSwitch_map_eq_ofKraus A B hA hB
  rw [hmap, switchMap_block]
  simp [orderedOp]

end

end QuantumSwitch
