import Accuracy.Cut.Mask

/-! # Recovery of the physical map and of the marked first moment -/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut

variable {T X Y Z R : Register} {I : Type} [Fintype I]

namespace Path

theorem op_done (A : Trial T I) :
    (done (T := T) (X := X)).operation A = LinearMap.id := by
  change MatrixMap.ofKraus (fun _ : Words 0 I => (1 : CMatrix X)) = _
  apply LinearMap.ext
  intro ρ
  simp [MatrixMap.ofKraus]

theorem op_pre (d : Path T Z Y) (U : Matrix Z X ℂ) (A : Trial T I) :
    (pre U d).operation A = (d.operation A).comp (Comb.lift U) := by
  change MatrixMap.ofKraus (fun z : Words d.m I => d.eval A z * U) = _
  rw [operation, Comb.lift, MatrixMap.ofKraus_comp_ofKraus]
  apply LinearMap.ext
  intro ρ
  simp [MatrixMap.ofKraus, Fintype.sum_prod_type]

theorem op_data (d : Path T (T.tensor R) Y) (A : Trial T I) :
    d.data.operation A =
      (d.operation A).comp (MatrixMap.kron (Circuit.ad A.data) (Channel.idChannel R).map) := by
  rw [Circuit.kron_ad_id, operation.eq_def d A, Circuit.ofKraus_comp_ad]
  rfl

theorem op_extra (d : Path T (T.tensor R) Y) (A : Trial T I) :
    d.extra.operation A =
      (d.operation A).comp (MatrixMap.kron (Circuit.ad A.extra) (Channel.idChannel R).map) := by
  rw [Circuit.kron_ad_id, operation.eq_def d A, Circuit.ofKraus_comp_ad]
  rfl

theorem op_loss (d : Path T (T.tensor R) Y) (A : Trial T I) :
    d.loss.operation A =
      (d.operation A).comp (MatrixMap.kron A.erased (Channel.idChannel R).map) := by
  rw [Trial.erased, Comb.kraus_memory, operation.eq_def d A, MatrixMap.ofKraus_comp_ofKraus]
  apply LinearMap.ext
  intro ρ
  change ∑ z : Words (d.m+1) I, d.loss.eval A z * ρ * (d.loss.eval A z)ᴴ = _
  rw [← (Fin.consEquiv (fun _ : Fin (d.m+1) => I)).sum_comp
    (fun z => d.loss.eval A z * ρ * (d.loss.eval A z)ᴴ)]
  apply Finset.sum_congr rfl
  rintro ⟨x,z⟩ _
  have hh : d.loss.eval A (Fin.cons x z) =
      d.eval A z * (A.loss x ⊗ₖ (1 : CMatrix R)) := by
    change d.eval A (fun i => (Fin.cons x z : Words (d.m+1) I) i.succ) *
      (A.loss ((Fin.cons x z : Words (d.m+1) I) 0) ⊗ₖ (1 : CMatrix R)) = _
    simp
  exact congrArg (fun u => u * ρ * uᴴ) hh

end Path

theorem kron_add {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (E F : MatrixMap W W) (Z : MatrixMap U U) :
    MatrixMap.kron (E+F) Z = MatrixMap.kron E Z + MatrixMap.kron F Z := by
  simpa using Circuit.kron_add_smul_left E F Z 1

theorem Trial.with_memory (A : Trial T I) (R : Register) :
    MatrixMap.kron A.run (Channel.idChannel R).map =
      MatrixMap.kron (Circuit.ad A.data) (Channel.idChannel R).map +
      (MatrixMap.kron (Circuit.ad A.extra) (Channel.idChannel R).map +
      MatrixMap.kron A.erased (Channel.idChannel R).map) := by
  rw [Trial.run, kron_add, kron_add]

theorem sum_comp {J X Y Z : Type} [Fintype J] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (F : J → MatrixMap Z Y) (M : MatrixMap X Z) :
    (∑ j, F j).comp M = ∑ j, (F j).comp M := by
  apply LinearMap.ext
  intro ρ
  simp [LinearMap.sum_apply]

theorem Prefix.sum_call {α : Type} [AddCommMonoid α] (d : Prefix T (T.tensor R) Y)
    (f : Path T (T.tensor R) Y → α) :
    ∑ j, f (d.call.path j) = (∑ j, f (d.path j).data) +
      ((∑ j, f (d.path j).extra) + ∑ j, f (d.path j).loss) := by
  rw [path]
  change ∑ j : d.masks ⊕ d.masks ⊕ d.masks, f (Sum.elim _ _ j) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem Prefix.expand (p : Prefix T X Y) (A : Trial T I) :
    p.run A.run = ∑ j, (p.path j).operation A := by
  induction p with
  | done =>
    change _ = ∑ _ : Unit, (Path.done (T := T) (X := _)).operation A
    rw [Fintype.sum_unique]
    exact (Path.op_done A).symm
  | pre U d ih =>
    rw [run, ih, sum_comp]
    exact Finset.sum_congr rfl fun j _ => (Path.op_pre (d.path j) U A).symm
  | @call R Y d ih =>
    rw [run, ih, Trial.with_memory, LinearMap.comp_add, LinearMap.comp_add]
    rw [sum_call d (fun p => p.operation A)]
    simp only [
      Path.op_data, Path.op_extra, Path.op_loss, sum_comp]

theorem Prefix.count (p : Prefix T X Y) (A : Trial T I) :
    p.mark A.run A.erased = ∑ j, ((p.path j).m : ℂ) • (p.path j).operation A := by
  induction p with
  | done => simp [mark, masks, path, Register.of, Path.m]
  | pre U d ih =>
    rw [mark, ih, sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_comp]
    exact congrArg (((d.path j).m : ℂ) • ·) (Path.op_pre (d.path j) U A).symm
  | @call R Y d ih =>
    rw [mark, ih, Trial.with_memory, LinearMap.comp_add, LinearMap.comp_add, d.expand]
    rw [sum_call d (fun p => (p.m : ℂ) • p.operation A)]
    simp only [Path.m, Path.op_data, Path.op_extra, Path.op_loss, sum_comp, LinearMap.smul_comp,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul, Finset.sum_add_distrib, add_assoc]

end QuantumSwitch.Accuracy.Cut
