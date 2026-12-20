import Accuracy.Blocks.Syntax

/-! # Exchanging the two names and the two controls -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut

def flipControl (T : Type) := Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl T)

theorem flip_op {T : Type} [Fintype T] (A B : CMatrix T) :
    (switchOp B A).submatrix (flipControl T) (flipControl T) = switchOp A B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [flipControl]

theorem flip_return {T : Type} [Fintype T] (A B : CMatrix T) (X : CMatrix (Fin 2 × T)) :
    let f := flipControl T
    (switchOp B A * X.submatrix f.symm f.symm * (switchOp B A)ᴴ).submatrix f f =
      switchOp A B * X * (switchOp A B)ᴴ := by
  let f := flipControl T
  have he : (X.submatrix f.symm f.symm).submatrix f f = X := by ext; simp
  dsimp only
  rw [← Matrix.submatrix_mul_equiv _ _ _ f,← Matrix.submatrix_mul_equiv _ _ _ f,
    ← Matrix.conjTranspose_submatrix,flip_op,he]

theorem flip_switch {T : Type} [Fintype T] [DecidableEq T] (A B : Channel T T) :
    (Channel.reindex (flipControl T).symm).comp
      ((qSwitch B A).comp (Channel.reindex (flipControl T))) = qSwitch A B := by
  obtain ⟨F,hf⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  obtain ⟨G,hg⟩ := MatrixMap.exists_kraus_of_choi_psd B.map B.completelyPositive
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [Wires.comp_map,Wires.comp_map,Wires.reindex_map,Wires.reindex_map,
    qSwitch_map_eq_ofKraus _ _ hg hf,qSwitch_map_eq_ofKraus _ _ hf hg]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_symm]
  ext x y
  rw [Matrix.submatrix_apply,Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (fun M => M x y) (flip_return (F i) (G j) X)

variable {T : Register} {M N : ℕ} {ε : ℝ} {c : SwitchCircuit T M N}

theorem process_direct (c : SwitchCircuit T M N) (A B : Channel T T) :
    process label c A B = c.output A B := by
  have hf : (fun s : Slots M N => if label s then A else B) =
      Sum.elim (fun _ => A) (fun _ => B) := by
    funext s
    cases s <;> rfl
  rw [process,hf]
  rfl

theorem direct (h : Simulates label c 0 ε) : c.Simulates ε := by
  intro A B
  rw [← process_direct]
  exact h A B

def exchange (c : SwitchCircuit T M N) : SwitchCircuit T M N :=
  (c.pre (X := T.controlled) (Channel.reindex (flipControl T))).post
    (Z := T.controlled) (Channel.reindex (flipControl T).symm)

theorem exchange_order (h : Prescribed (other label) c) :
    Prescribed (other label) (exchange c) :=
  ordered_post (ordered_pre h _) _

theorem exchange_simulates (h : Simulates (other label) c 0 ε) : (exchange c).Simulates ε := by
  intro A B
  have he : (exchange c).output A B =
      (Channel.reindex (flipControl T).symm).comp
        ((process (other label) c B A).comp (Channel.reindex (flipControl T))) := by
    apply Wires.channel_eq_of_map_eq
    change _ = (Channel.reindex (flipControl T).symm).map.comp
      ((process (other label) c B A).map.comp (Channel.reindex (flipControl T)).map)
    rw [← process_direct,process_map,process_map,fill_other,exchange,Circuit.run_post,
      Circuit.run_pre]
  rw [he,← flip_switch A B]
  exact ((h B A).pre _).post _

end QuantumSwitch.Accuracy.Blocks
