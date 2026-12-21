import Accuracy.Optimal.Precision.BackA
import Accuracy.Optimal.Precision.DirectWeights

/-! # Distinct pairs ending in a derivative -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BackTransfer
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (r : Fin q)
  (I : Finset (Fin q)) (v : S.Evidence C a → ℂ) (l : Pair k)
  (M : Pair k → CMatrix (S.Evidence C a))
  {V W : CMatrix (Tape k q)} {H : ℝ}

def along (I : Finset (Fin q)) (v : S.Evidence C a → ℂ)
    (M : Pair k → CMatrix (S.Evidence C a)) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ m, M m *ᵥ S.aFree C a c e l m I v

theorem slide (h : ∀ s ∈ I, ∀ m, S.atomA C a c e s l m * M m =
      M m * S.atomA C a c e s l m) :
    (k:ℂ)⁻¹ • (∑ s ∈ I, ∑ m, S.atomA C a c e s l m *ᵥ (M m *ᵥ v)) =
      along S C a c e I v M l := by
  rw [along,Finset.sum_comm]
  simp only [Setting.aFree,Matrix.mulVec_sum,Matrix.mulVec_mulVec]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s hs => ?_)
  rw [h s hs]

theorem first :
    S.backFirst C a F c e v I r l =
      along S C a c e (I ∩ Finset.Iio r) v (S.deltaFirst C a F c e r) l :=
  slide S C a c e _ v l _ (fun s hs m =>
    S.markAA C a F c e s l m 1 r (fixedA S.G S.O F c e m)
      (Finset.mem_Iio.mp (Finset.mem_inter.mp hs).2))

theorem last :
    S.backLast C a F c e v I r l =
      along S C a c e (I ∩ Finset.Iic r) v (S.deltaLast C a F c e r) l :=
  slide S C a c e _ v l _ (fun s hs m =>
    S.markAB C a F c e s l m 1 r (fixedB S.G S.O F c e m)
      (Finset.mem_Iic.mp (Finset.mem_inter.mp hs).2))

theorem rare (h : S.Large) (hp : IsStarProjection V)
    (hm : ∀ m, Rare q 64 (S.takeTape C a false V) (M m *ᵥ v)) :
    Rare q 44 (S.takeTape C a false V)
      ((k:ℂ)⁻¹ • ∑ s ∈ I, ∑ m, S.atomA C a c e s l m *ᵥ (M m *ᵥ v)) := by
  refine Rare.scale ?_ (by
    rw [norm_inv,Complex.norm_natCast]; exact inv_le_one_of_one_le₀ h.size.base)
  refine Rare.sum h.size.slots ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)) ?_
  intro s _
  exact Rare.sum_all h.size.slots h.size.indices fun m =>
    S.rare_mark_right C a c e s l m 1 h.size h.fee hp Setting.ideal_unit
      ((hm m).lower h.size.slots (by decide))

def rate (K : ℕ) (B : ℝ) := 1 + tagCost K * ‖fee K B‖^2

theorem rate_ge (K : ℕ) (B : ℝ) : 1 ≤ rate K B :=
  le_add_of_nonneg_right (mul_nonneg (tagCost_nn K) (sq_nonneg _))

theorem cost (hc : c ≠ e) (hm : RowNorm (tagCost K / k) M)
    {J : Finset (Fin q)} (hJ : J ⊆ I) :
    (∑ l, weight (along S C a c e J (S.state C a F p) M l)) ≤
      rate K S.B * I.card / k := by
  let v l m := S.aFree C a c e l m J (S.state C a F p)
  refine (Finset.sum_le_sum fun l _ => hm.scaled_sum (v l)).trans ?_
  rw [← Finset.mul_sum]
  have ht := tagCost_nn K
  refine (mul_le_mul_of_nonneg_left (S.free_a C a F c e J p hc) (by positivity)).trans ?_
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  calc
    _ = (tagCost K * ‖fee K S.B‖^2) * J.card / k := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hk.le
      exact mul_le_mul (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
        (Nat.cast_le.mpr (Finset.card_le_card hJ)) (by positivity)
        (zero_le_one.trans (rate_ge K S.B))

end QuantumSwitch.Accuracy.Optimal.Shared.BackTransfer
