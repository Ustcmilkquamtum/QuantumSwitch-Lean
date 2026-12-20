import Paper.Exact.Selection
import QuantumSwitch.Channels.Switch
import QuantumSwitch.Circuits.Multilinear
import QuantumSwitch.Circuits.Retention

/-!
# The complete channel of the selected-pair average

We use genuine mixtures of the two input channels. Both the simulator
and the target are evaluated as full matrix maps. In particular, the
coefficient identity includes the off-diagonal control blocks.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT Function
open scoped Matrix ComplexOrder MatrixOrder

variable {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

/-- The Choi operator is linear in the map. -/
theorem choi_blend (A B : MatrixMap T U) (z : ℂ) :
    MatrixMap.choi (blend A B z) = blend (MatrixMap.choi A) (MatrixMap.choi B) z := by
  ext i j
  rfl

theorem cp_blend (A B : Channel T U) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    MatrixMap.IsCompletelyPositive (blend A.map B.map t) := by
  rw [MatrixMap.IsCompletelyPositive, choi_blend]
  have h0 : (0 : ℂ) ≤ t := by exact_mod_cast ht.1
  have h1 : (t : ℂ) ≤ 1 := by exact_mod_cast ht.2
  have eq (a b : CMatrix (T × U)) : blend a b t = (1 - (t : ℂ)) • a + (t : ℂ) • b := by
    unfold blend
    module
  rw [eq]
  exact (Matrix.PosSemidef.smul A.completelyPositive (sub_nonneg.mpr h1)).add
    (Matrix.PosSemidef.smul B.completelyPositive h0)

def mix (A B : Channel T U) (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Channel T U where
  map := blend A.map B.map t
  completelyPositive := cp_blend A B t ht
  tracePreserving := by
    intro ρ
    simp [blend, A.tracePreserving ρ, B.tracePreserving ρ]
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (cp_blend A B t ht)

private theorem transform_blend {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (F : MatrixMap T U) (A : I → CMatrix T) (B : J → CMatrix T) (C : K → CMatrix T)
    (z : ℂ) (hc : MatrixMap.ofKraus C = blend (MatrixMap.ofKraus A) (MatrixMap.ofKraus B) z) :
    MatrixMap.ofKraus (fun k => F (C k)) =
      blend (MatrixMap.ofKraus (fun i => F (A i))) (MatrixMap.ofKraus (fun j => F (B j))) z := by
  apply MatrixMap.choi_inj
  rw [choi_blend, choi_kraus_transform, choi_kraus_transform, choi_kraus_transform, hc,
    choi_blend]
  simp only [blend, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem switchMap_left (A : Channel T T) {J : Type} [Fintype J]
    (B : Channel T T) (L : J → CMatrix T) (hB : B.map = MatrixMap.ofKraus L)
    {I : Type} [Fintype I] (K : I → CMatrix T) (hA : A.map = MatrixMap.ofKraus K) :
    (qSwitch A B).map =
      ∑ j, MatrixMap.ofKraus (fun i => switchOpLeft (L j) (K i)) := by
  rw [qSwitch_map_eq_ofKraus A B hA hB]
  apply LinearMap.ext; intro ρ
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    LinearMap.sum_apply]
  rw [Finset.sum_comm]
  rfl

private theorem switchMap_right (A : Channel T T) {I : Type} [Fintype I]
    (B : Channel T T) (K : I → CMatrix T) (hA : A.map = MatrixMap.ofKraus K)
    {J : Type} [Fintype J] (L : J → CMatrix T) (hB : B.map = MatrixMap.ofKraus L) :
    (qSwitch A B).map =
      ∑ i, MatrixMap.ofKraus (fun j => switchOpRight (K i) (L j)) := by
  rw [qSwitch_map_eq_ofKraus A B hA hB]
  apply LinearMap.ext; intro ρ
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    LinearMap.sum_apply]
  rfl

/-- Linearity of the switched channel in the first channel. -/
theorem qSwitch_blend_left (A A' C B : Channel T T) (z : ℂ)
    (h : C.map = blend A.map A'.map z) :
    (qSwitch C B).map = blend (qSwitch A B).map (qSwitch A' B).map z := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  obtain ⟨K', hK'⟩ := MatrixMap.exists_kraus_of_choi_psd A'.map A'.completelyPositive
  obtain ⟨D, hD⟩ := MatrixMap.exists_kraus_of_choi_psd C.map C.completelyPositive
  obtain ⟨L, hL⟩ := MatrixMap.exists_kraus_of_choi_psd B.map B.completelyPositive
  rw [switchMap_left C B L hL D hD, switchMap_left A B L hL K hK,
    switchMap_left A' B L hL K' hK']
  rw [hK, hK', hD] at h
  simp only [blend, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => transform_blend (switchOpLeft (L j)) K K' D z h

/-- Linearity in the second channel, including the interference block. -/
theorem qSwitch_blend_right (A B B' C : Channel T T) (z : ℂ)
    (h : C.map = blend B.map B'.map z) :
    (qSwitch A C).map = blend (qSwitch A B).map (qSwitch A B').map z := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  obtain ⟨L, hL⟩ := MatrixMap.exists_kraus_of_choi_psd B.map B.completelyPositive
  obtain ⟨L', hL'⟩ := MatrixMap.exists_kraus_of_choi_psd B'.map B'.completelyPositive
  obtain ⟨D, hD⟩ := MatrixMap.exists_kraus_of_choi_psd C.map C.completelyPositive
  rw [switchMap_right A C K hK D hD, switchMap_right A B K hK L hL,
    switchMap_right A B' K hK L' hL']
  rw [hL, hL', hD] at h
  simp only [blend, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => transform_blend (switchOpRight (K i)) L L' D z h

/-- Full interleaving of the control and target for arbitrary inputs and
a positive dilution in each slot. -/
def diluted {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1)
    (X Y : Channel T T) : Channel (Fin 2 × T) (Fin 2 × T) :=
  qSwitch (mix (Channel.idChannel T) X a ⟨ha.1.le, ha.2⟩)
    (mix (Channel.idChannel T) Y b ⟨hb.1.le, hb.2⟩)

private theorem blend_expand {V : Type} [AddCommGroup V] [Module ℂ V]
    (I X Y D : V) (a b : ℂ) :
    blend (blend I Y b) (blend X D b) a =
      (a * b) • D + (a * (1 - b)) • X +
      ((1 - a) * b) • Y + ((1 - a) * (1 - b)) • I := by
  unfold blend
  module

theorem diluted_map {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1)
    (X Y : Channel T T) :
    (diluted ha hb X Y).map =
      ((a : ℂ) * b) • (qSwitch X Y).map +
      ((a : ℂ) * (1 - b)) • (qSwitch X (Channel.idChannel T)).map +
      ((1 - (a : ℂ)) * b) • (qSwitch (Channel.idChannel T) Y).map +
      ((1 - (a : ℂ)) * (1 - b)) •
        (qSwitch (Channel.idChannel T) (Channel.idChannel T)).map := by
  let I := Channel.idChannel T
  let X' := mix I X a ⟨ha.1.le, ha.2⟩
  let Y' := mix I Y b ⟨hb.1.le, hb.2⟩
  have hX : X'.map = blend I.map X.map a := rfl
  have hY : Y'.map = blend I.map Y.map b := rfl
  change (qSwitch X' Y').map = _
  rw [qSwitch_blend_left I X X' Y' a hX,
    qSwitch_blend_right I I Y Y' b hY, qSwitch_blend_right X I Y Y' b hY]
  exact blend_expand _ _ _ _ a b

variable {S : Type} [DecidableEq S] {d P F : Register} {Ω A B : Finset S}

abbrev oraclePorts (d : Register) : S → Ports := fun _ => Ports.endomorphism d
abbrev Simulator (d : Register) (Ω : Finset S) :=
  Circuit (oraclePorts d) d.controlled d.controlled Ω

theorem run_affine (c : Circuit (oraclePorts d) P F Ω) (h : A ⊆ Ω) :
    SeparatelyAffine (V := MatrixMap d d) A c.run := by
  intro i hi R x y t
  have hs := h hi
  have add := c.run_update_add_smul i hs R x (y - x) 1
  rw [one_smul, one_smul, add_sub_cancel] at add
  rw [blend, c.run_update_add_smul i hs, blend, add, add_sub_cancel_left]

def Simulates (c : Simulator d Ω) (A B : Finset S) : Prop :=
  ∀ X Y : Channel d d,
    c.run (filled A B (Channel.idChannel d).map X.map Y.map) = (qSwitch X Y).map

/-- S2.2, without dividing by the number of retained pairs. -/
theorem selected_sum {c : Simulator d Ω} (hA : A ⊆ Ω) (hB : B ⊆ Ω)
    (hd : Disjoint A B) (hs : Simulates c A B) (X Y : Channel d d) :
    (∑ i ∈ A, ∑ j ∈ B, c.run (filled {i} {j} (Channel.idChannel d).map X.map Y.map)) =
    (qSwitch X Y).map + ((B.card : ℂ) - 1) • (qSwitch X (Channel.idChannel d)).map +
      ((A.card : ℂ) - 1) • (qSwitch (Channel.idChannel d) Y).map +
      (((A.card : ℂ) - 1) * ((B.card : ℂ) - 1)) •
        (qSwitch (Channel.idChannel d) (Channel.idChannel d)).map := by
  apply select_pair hd (run_affine c hA) (run_affine c hB)
  intro u v hu hv
  let I := Channel.idChannel d
  let X' := mix I X u hu
  let Y' := mix I Y v hv
  have hX : X'.map = blend I.map X.map u := rfl
  have hY : Y'.map = blend I.map Y.map v := rfl
  exact (hs X' Y').trans <| by
    rw [qSwitch_blend_left I X X' Y' u hX, qSwitch_blend_right I I Y Y' v hY,
      qSwitch_blend_right X I Y Y' v hY]

end QuantumSwitch.Paper.Exact
