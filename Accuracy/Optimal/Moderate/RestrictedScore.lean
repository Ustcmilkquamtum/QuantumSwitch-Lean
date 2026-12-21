import Accuracy.Optimal.Moderate.PairCut
import Accuracy.Lower.Frame.Filter

/-!
# A common support restriction on either captured list

In the first case the reference is compressed by the transpose of the
support projector. In the second case the captured coordinate itself
is a component of the spectator. Both give the same dimensional factor.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n h : ℕ} {T G D : Type} [Fintype T] [DecidableEq T]
    [Fintype D] [DecidableEq D] {I : Finset (Fin n)} {s : Fin n}

def supported (K : Matrix T D ℂ) (I : Finset (Fin n)) (v : Wave n T G) : Prop :=
  ∀ t ∈ I, (site (stored t)).act (K * Kᴴ) v = v

omit [DecidableEq D] in
theorem support_last {K : Matrix T D ℂ} {v : Wave n T G} (hv : supported K I v) (s : Fin n) :
    supported K I (lastTest s v) := by
  intro t ht
  rw [lastTest,site_link (by simp [stored,half]) (by simp [stored,target]),hv t ht]

omit [DecidableEq D] in
theorem slide_middle {K : Matrix T D ℂ} {v : Wave n T G} (hv : supported K I v)
    {t : Fin n} (ht : t ∈ I) (hs : s ∉ I) :
    top t (middle t s v) =
      top t (middle t s ((site ref).act (K * Kᴴ)ᵀ v)) := by
  have hts : t ≠ s := by rintro rfl; contradiction
  have he : (site (stored t)).act (K * Kᴴ) (middle t s v) = middle t s v := by
    rw [middle,site_link (by simp [stored,half]) (by simp [stored,hts]),hv t ht]
  rw [top, middle,← site_link (show ref ≠ half t by simp [ref,half])
    (show ref ≠ stored s by simp [ref,stored]),
    ← slide (show ref ≠ stored t by simp [ref,stored]),he]

omit [DecidableEq T] in
theorem site_proj {K : Matrix T D ℂ} (hk : Kᴴ * K = 1) :
    (K * Kᴴ)ᴴ = K * Kᴴ ∧ (K * Kᴴ) * (K * Kᴴ) = K * Kᴴ := by
  constructor
  · simp
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,hk,Matrix.one_mul]

variable [Fintype G] [Nonempty T] [Nonempty D]

theorem ref_pair_bound (hs : s ∉ I) (hh : 0 < h) {K : Matrix T D ℂ} (hk : Kᴴ * K = 1)
    (v : Wave n T G) (hv : (site ref).act (K * Kᴴ) v = v) :
    ∑ t ∈ I, weight (top t (middle t s v)) ≤
      2 * ((((Fintype.card T : ℝ) * Fintype.card D + h) / (Fintype.card T : ℝ)^2) * weight v +
        I.card * xyLoss I h v) := by
  let E := K ⊗ₖ (1 : CMatrix T)
  have hie : Eᴴ * E = 1 := iso_tensor hk (iso_id _)
  have hfix : (site none).act (E * Eᴴ) (group (readAt s) v) = group (readAt s) v := by
    rw [show E * Eᴴ = (K * Kᴴ) ⊗ₖ (1 : CMatrix T) by
      simp [E,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul],
      group_site_left]
    change group _ ((site (readAt s ref)).act (K * Kᴴ) v) = _
    rw [read_ref,hv]
  have he := pair_estimate hs hh hie v hfix
  rw [Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card D : ℝ)] at he
  exact he

theorem upper_pair_bound (hs : s ∉ I) (hh : 0 < h) {K : Matrix T D ℂ} (hk : Kᴴ * K = 1)
    (v : Wave n T G) (hv : supported K I v) :
    ∑ t ∈ I, weight (top t (middle t s v)) ≤
      2 * ((((Fintype.card T : ℝ) * Fintype.card D + h) / (Fintype.card T : ℝ)^2) * weight v +
        I.card * xyLoss I h v) := by
  let F := Kᴴᵀ
  have hf : Fᴴ * F = 1 := by
    unfold F
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      Matrix.conjTranspose_conjTranspose,← Matrix.transpose_mul,hk,Matrix.transpose_one]
  have ht : (K * Kᴴ)ᵀ = F * Fᴴ := by
    unfold F
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      Matrix.conjTranspose_conjTranspose,Matrix.transpose_mul]
  let w := (site ref).act (F * Fᴴ) v
  have he (t : Fin n) (ha : t ∈ I) : top t (middle t s v) = top t (middle t s w) := by
    unfold w
    rw [← ht]
    exact slide_middle hv ha hs
  have hp : Projector ((site ref).act (F * Fᴴ) : Module.End ℂ (Wave n T G)) :=
    Block.projector _ (site_proj hf).1 (site_proj hf).2
  rw [Finset.sum_congr rfl (fun t ha => congrArg weight (he t ha))]
  refine (ref_pair_bound hs hh hf w (hp.square v)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hp.bound _) (by positivity))
    (mul_le_mul_of_nonneg_left (xyLoss_ref (site_proj hf).1 (site_proj hf).2 I h v)
      (by positivity))) (by positivity)

theorem lower_pair_bound (hs : s ∉ I) (hh : 0 < h) {K : Matrix T D ℂ} (hk : Kᴴ * K = 1)
    (v : Wave n T G) (hv : (site (stored s)).act (K * Kᴴ) v = v) :
    ∑ t ∈ I, weight (top t (middle t s v)) ≤
      2 * ((((Fintype.card T : ℝ) * Fintype.card D + h) / (Fintype.card T : ℝ)^2) * weight v +
        I.card * xyLoss I h v) := by
  let E := (1 : CMatrix T) ⊗ₖ K
  have hie : Eᴴ * E = 1 := iso_tensor (iso_id _) hk
  have hfix : (site none).act (E * Eᴴ) (group (readAt s) v) = group (readAt s) v := by
    rw [show E * Eᴴ = (1 : CMatrix T) ⊗ₖ (K * Kᴴ) by
      simp [E,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul],
      group_site_right]
    change group _ ((site (readAt s target)).act (K * Kᴴ) v) = _
    rw [read_answer,hv]
  have he := pair_estimate hs hh hie v hfix
  rw [Fintype.card_prod,Nat.cast_mul] at he
  exact he

end QuantumSwitch.Accuracy.Optimal.Moderate
