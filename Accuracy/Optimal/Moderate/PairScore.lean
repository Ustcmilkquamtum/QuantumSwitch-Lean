import Accuracy.Optimal.Moderate.PairRows
import Accuracy.Optimal.Moderate.PortEstimate
import Paper.Lower.Reverse.Tests

/-! # Scores on pairs in one logical order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n h : ℕ} {T G : Type} [Fintype T] [DecidableEq T]

def xy (I : Finset (Fin n)) : Fin I.card ↪ Option (Fin n) where
  toFun i := some (inside I i)
  inj' _ _ he := (inside I).injective (Option.some.inj he)

def ys (I : Finset (Fin n)) : Fin I.card ↪ Site n where
  toFun i := half (inside I i)
  inj' _ _ he := (inside I).injective (Option.some.inj (Sum.inr.inj he))

def xs (I : Finset (Fin n)) : Fin I.card ↪ Site n where
  toFun i := stored (inside I i)
  inj' _ _ he := (inside I).injective (Option.some.inj (Sum.inl.inj he))

def readAt (s : Fin n) : Perm (Site n) := swap target (stored s)

theorem read_ref (s : Fin n) : readAt s ref = ref :=
  swap_apply_of_ne_of_ne (by simp [ref,target]) (by simp [ref,stored])

theorem read_x {s t : Fin n} (ht : t ≠ s) : readAt s (stored t) = stored t :=
  swap_apply_of_ne_of_ne (by simp [stored,target]) (by simp [stored,ht])

theorem read_y (s t : Fin n) : readAt s (half t) = half t :=
  swap_apply_of_ne_of_ne (by simp [half,target]) (by simp [half,stored])

theorem read_answer (s : Fin n) : readAt s target = stored s :=
  swap_apply_left _ _

abbrev top (t : Fin n) : Module.End ℂ (Wave n T G) := link ref (stored t)
abbrev middle (t s : Fin n) : Module.End ℂ (Wave n T G) := link (half t) (stored s)
abbrev lastTest (s : Fin n) : Module.End ℂ (Wave n T G) := link (half s) target

theorem group_tests {s t : Fin n} (ht : t ≠ s) (v : Wave n T G) :
    link none (some t) (group (readAt s) v) =
      group (readAt s) (top t (middle t s v)) := by
  rw [group_link]
  change group _ (link (readAt s ref) (readAt s (stored t))
    (link (readAt s target) (readAt s (half t)) v)) = _
  rw [read_ref,read_x ht,read_answer,read_y,
    link_symm (show stored s ≠ half t by simp [stored,half])]
def xyCap (I : Finset (Fin n)) (h : ℕ) : Module.End ℂ (Wave n T G) :=
  (group 1).symm.toLinearMap.comp ((row (xy I) h).comp (group 1).toLinearMap)

theorem xyCap_group (I : Finset (Fin n)) (h : ℕ) (v : Wave n T G) :
    group 1 (xyCap I h v) = row (xy I) h (group 1 v) := by
  simp [xyCap]

variable [Fintype G]

def xyLoss (I : Finset (Fin n)) (h : ℕ) (v : Wave n T G) :=
  weight (v - xyCap I h v)

theorem xyLoss_eq (I : Finset (Fin n)) (h : ℕ) (v : Wave n T G) :
    xyLoss I h v = weight (group 1 v - row (xy I) h (group 1 v)) := by
  rw [← xyCap_group,← map_sub,group_weight,xyLoss]

theorem xyLoss_read {s : Fin n} {I : Finset (Fin n)} (hs : s ∉ I) (h : ℕ) (v : Wave n T G) :
    xyLoss I h v = weight (group (readAt s) v - row (xy I) h (group (readAt s) v)) := by
  rw [xyLoss_eq]
  refine (row_shift_loss (e := xy I) (p := readAt s) ?_ ?_ h v).symm
  · intro i
    exact read_x (fun he => hs (he ▸ inside_mem I i))
  · intro i
    exact read_y _ _

variable [Nonempty T] {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem pair_estimate {s : Fin n} {I : Finset (Fin n)} (hs : s ∉ I) (hh : 0 < h)
    {K : Matrix (T × T) D ℂ} (hk : Kᴴ * K = 1) (v : Wave n T G)
    (he : (site none).act (K * Kᴴ) (group (readAt s) v) = group (readAt s) v) :
    ∑ t ∈ I, weight (top t (middle t s v)) ≤
      2 * ((((Fintype.card D : ℝ) + h) / (Fintype.card T : ℝ)^2) * weight v +
        I.card * xyLoss I h v) := by
  have hz (i : Fin I.card) : xy I i ≠ none := by simp [xy]
  have ha := link_estimate (xy I) hz hk hh (group (readAt s) v) he
  have ha' (i : Fin I.card) : link none (xy I i) (group (readAt s) v) =
      group (readAt s) (top (inside I i) (middle (inside I i) s v)) :=
    group_tests (t := inside I i) (s := s) (fun hi => hs (hi ▸ inside_mem I i)) v
  simp only [ha',group_weight, Fintype.card_prod,Nat.cast_pow,← pow_two,← xyLoss_read hs] at ha
  rw [← sum_inside]
  exact ha

end QuantumSwitch.Accuracy.Optimal.Moderate
