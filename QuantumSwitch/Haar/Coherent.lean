import QuantumSwitch.Haar.Extraction

/-! # Coherent content correction over independent pattern and spectator coordinates -/

open Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K I : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype K] [DecidableEq K] [Fintype I] {ι : K ↪ E} {N M : ℕ}
    {n m : I → ℕ} {V : I → FamilyC E} {w p : I → BiPoly E K}

theorem twisted_bound {B : ℝ} (h : ∀ i, Extracts ι N M (n i) (m i) (V i) (w i))
    (hb : ∀ z u : ℂ, ‖z‖ = 1 → ‖u‖ = 1 → sqSum (fun i => V i z u) ≤ B)
    {q : I → BiPoly E K} (hq : ∀ i, Lowered (n i) (m i) (q i)) :
    ‖(∑ i, bip (ev ι (q i)) (ev ι (w i))) / (Fintype.card E : ℂ)^2 -
      ∑ i, bip (ev ι (q i)) (V i 1 1)‖ ≤
        correction (Fintype.card E) N M *
          (Real.sqrt (sqSum (fun i => ev ι (q i))) * Real.sqrt B) := by
  have ha := Wave.sum univ _ _ (fun i _ => (h i).wave _ (hq i))
  have h₁ (z u : ℂ) (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
      ‖∑ i, bip (ev ι (twist (n i-1) (m i-1) (q i) z u)) (V i z u)‖ ≤
        Real.sqrt (sqSum (fun i => ev ι (q i))) * Real.sqrt B := by
    let F := fun i => ev ι (twist (n i-1) (m i-1) (q i) z u)
    have he : sqSum F = sqSum (fun i => ev ι (q i)) := by
      exact sum_congr rfl fun i _ => congrArg (fun a : ℝ => a^2)
        (norm_twist (full ι) (full ι) (hq i).1 hz hu)
    refine (bip_family F (fun i => V i z u)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb _ _ hz hu)) (Real.sqrt_nonneg _)
  have hf := ha.bound Fintype.card_pos h₁
  simpa only [fun i => twist_one (hq i).1] using hf

theorem projected_error {B : ℝ} (h : ∀ i, Extracts ι N M (n i) (m i) (V i) (w i))
    (hb : ∀ z u : ℂ, ‖z‖ = 1 → ‖u‖ = 1 → sqSum (fun i => V i z u) ≤ B)
    (hp : ∀ i, Lowered (n i) (m i) (p i))
    (ht : ∀ i q, bip (ev ι q) (V i 1 1) = bip (ev ι q) (ev ι (p i))) :
    sqSum (fun i => invSquare E • ev ι (w i) - ev ι (p i)) ≤
      correction (Fintype.card E) N M ^ 2 * B := by
  let q := fun i => invSquare E • w i - p i
  have hq (i) : Lowered (n i) (m i) (q i) :=
    ((h i).degree.smul _).sub (hp i)
  have he (i) : ev ι (q i) = invSquare E • ev ι (w i) - ev ι (p i) := by
    simp only [q,map_sub,map_smul]
  have hu := twisted_bound h hb hq
  have ha : (∑ i, bip (ev ι (q i)) (ev ι (w i))) / (Fintype.card E : ℂ)^2 -
      (∑ i, bip (ev ι (q i)) (V i 1 1)) = (sqSum (fun i => ev ι (q i)) : ℂ) := by
    rw [Finset.sum_div,← sum_sub_distrib,← bip_diagonal]
    refine sum_congr rfl fun i _ => ?_
    rw [ht i, he i,bip_sub _ (invSquare E • ev ι (w i)), bip_smul,invSquare]
    ring
  rw [ha,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqSum_nonneg _)] at hu
  have hB := (sqSum_nonneg _).trans (hb 1 1 norm_one norm_one)
  simpa only [he] using close_sqrt (sqSum_nonneg _) hB hu

theorem projection_loss {V : Cont E} {p q : BiPoly E K}
    (ht : ∀ r, bip (ev ι r) V = bip (ev ι r) (ev ι p)) :
    ‖embedL E (V - ev ι q)‖^2 =
      ‖embedL E (V - ev ι p)‖^2 + ‖embedL E (ev ι q - ev ι p)‖^2 := by
  have ho : bip (ev ι p - ev ι q) (V - ev ι p) = 0 := by
    rw [bip_sub_left,bip_sub,bip_sub,ht,ht]
    ring
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (show bip _ _ = 0 from ho)
  simp only [← sq] at he
  rw [show V - ev ι q = ev ι p - ev ι q + (V - ev ι p) by abel,map_add,he,add_comm]
  congr 1
  rw [map_sub, map_sub, norm_sub_rev]

theorem extraction_error {R B : ℝ} (h : ∀ i, Extracts ι N M (n i) (m i) (V i) (w i))
    (hb : ∀ z u : ℂ, ‖z‖ = 1 → ‖u‖ = 1 → sqSum (fun i => V i z u) ≤ B)
    (hr : ∀ (a b : I → Cont E) (p : I → BiPoly E K),
      (∀ i, Square ι (V i 1 1) (a i) (b i) (ev ι (p i))) →
      sqSum (fun i => V i 1 1 - ev ι (p i)) ≤ R) :
    sqSum (fun i => V i 1 1 - invSquare E • ev ι (w i)) ≤
      R + correction (Fintype.card E) N M ^ 2 * B := by
  have hs (i) : ∃ a b, ∃ p, Lowered (n i) (m i) p ∧
      Square ι (V i 1 1) a b (ev ι p) := (h i).split
  choose a b p hp hsq using hs
  have ht := fun i => (hsq i).test
  have he (i) := projection_loss (q := invSquare E • w i) (ht i)
  simp only [map_smul] at he
  unfold sqSum
  simp_rw [he,sum_add_distrib]
  exact add_le_add (hr a b p hsq) (projected_error h hb hp ht)

end QuantumSwitch.Haar
