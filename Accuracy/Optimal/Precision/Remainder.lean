import Accuracy.Optimal.Precision.DiagonalPair
import Accuracy.Optimal.Precision.Detection

/-!
# The averaged BA residual
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open MeasureTheory

theorem Film.duet_le_const {X : Type} [Fintype X] [NeZero k] {x y : Film k K X} {a : ℝ}
    (h : ∀ w, ‖overlap (x w) (y w)‖ ≤ a) : ‖x.duet y‖ ≤ a := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono (x.integrable_pair y).norm (integrable_const a) h

theorem slots_eq (q k : ℕ) [NeZero k] : (q:ℝ) = k^2 * load q k := by
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [load]
  field_simp

theorem sqrt_slots {q : ℕ} [NeZero k] (h : Real.sqrt k ≤ load q k) :
    Real.sqrt q ≤ k * load q k := by
  have h1 := one_load h
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  conv => lhs; rw [slots_eq q k]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem residual_cost {q : ℕ} [NeZero k] {D a : ℝ}
    (h : Real.sqrt k ≤ load q k) (ha : 0 ≤ a)
    (hd : 0 ≤ D) (hk : 32*D*a ≤ k) :
    (q:ℝ) * ((k:ℝ)⁻¹^5 * (D * ((k:ℝ)^2 * (4*Real.sqrt q*(a*price q k))))) ≤ 1/32 := by
  have hl := one_load h
  have hs := sqrt_slots h
  have ht := (price_pos h).le
  have hq : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  calc
    _ ≤ (q:ℝ) * ((k:ℝ)⁻¹^5 * (D * ((k:ℝ)^2 * (4*(k*load q k)*(a*price q k))))) := by
        gcongr
    _ = D*a/k := by
        conv => lhs; rw [slots_eq q k]
        rw [price]
        have : 0 < load q k := by linarith
        field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ hq (by norm_num)]; linarith

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p r : Trial K) (t : Fin q) (b : Tag K) (g : Pair k)

theorem rebate_pair {z : ℝ} (hz : 0 ≤ z) (h : Prior.Allowed S.O z S.G) :
    ‖overlap (S.state C a F p) (S.rebate C a F t g b *ᵥ
      S.linked C a b t (S.state C a F r))‖ ≤ 4*Real.sqrt q*(‖fee K S.B‖*z) := by
  have h1 := (S.rebate_bound C a F t g b) (S.linked C a b t (S.state C a F r))
  have h2 := mul_le_mul_of_nonneg_left (S.linked_weight C a F b t r hz h) (by norm_num : (0:ℝ) ≤ 16)
  refine (overlap_le (S.state_mass C a F p).le (h1.trans h2)).trans ?_
  rw [Real.sqrt_one,one_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ q),Real.sqrt_sq (by positivity),
    show Real.sqrt 16 = 4 by norm_num,← mul_assoc]

theorem remainder_path (hl : Real.sqrt k ≤ load q k)
    (h : Prior.Allowed S.O (price q k) S.G)
    (hk : 32*(Fintype.card (Tag K):ℝ)*‖fee K S.B‖ ≤ k) :
    ‖overlap (S.state C a F p)
      (S.pathA C a F 0 1 (S.state C a F r))‖ ≤ 1/32 := by
  rw [S.pair_ba C a F (S.state_initial C a F p) (S.state_initial C a F r)]
  refine (norm_sum_le _ _).trans ?_
  let B := 4*Real.sqrt q*(‖fee K S.B‖*price q k)
  have ht (t : Fin q) (b : Tag K) :
      ‖∑ g, overlap (S.state C a F p) (S.rebate C a F t g b *ᵥ
        S.linked C a b t (S.state C a F r))‖ ≤ (k:ℝ)^2 * B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun g _ => S.rebate_pair C a F p r t b g (price_pos hl).le h)).trans ?_)
    simp [Pair,B,pow_two]
  refine le_trans (b := ∑ _ : Fin q, (k:ℝ)⁻¹^5 * ∑ _ : Tag K, (k:ℝ)^2 * B) ?_ ?_
  · refine Finset.sum_le_sum fun t _ => ?_
    rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => ht t b)) (by positivity)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact residual_cost hl (norm_nonneg _) (by positivity) hk

theorem remainder_estimate (hl : Real.sqrt k ≤ load q k)
    (h : Prior.Allowed S.O (price q k) S.G)
    (hk : 32*(Fintype.card (Tag K):ℝ)*‖fee K S.B‖ ≤ k) :
    ‖(S.packet C a p).field.duet
      ((S.packet C a r).ba 0 1 S.G S.O (S.paid C a 0 1).reverse)‖ ≤ 1/32 := by
  apply Film.duet_le_const
  intro w
  rw [path_ba]
  exact S.remainder_path C a (frames w) p r hl h hk

theorem full_remainder (hl : Real.sqrt k ≤ load q k)
    (h : Prior.Allowed S.O (price q k) S.G)
    (hk : 32*(Fintype.card (Tag K):ℝ)*‖fee K S.B‖ ≤ k) :
    ‖((S.capture C a).run S.G S.O a 1 0).field.duet
      ((S.capture C a).actionBA S.G S.O a (S.paid C a 0 1) 0 1)‖ ≤ 1/32 :=
  S.remainder_estimate C a (a,1,0) (a,1,1) hl h hk

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
