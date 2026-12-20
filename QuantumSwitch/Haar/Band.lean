import QuantumSwitch.Haar.Insertion
import QuantumSwitch.Haar.Levels
import QuantumSwitch.Haar.Correction

/-! # Frequency restriction for a single removed box -/

open Matrix MvPolynomial Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K L : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Nonempty L]
  {n : ℕ} {b c : ℤ} {p q : Poly E K}

omit [Fintype K] [DecidableEq K] [DecidableEq E] in
theorem Model.ip_sum_left (M : Model E K L) {A : Type} (s : Finset A)
    (f : A → Poly E K) (q : Poly E K) :
    M.ip (∑ i ∈ s, f i) q = ∑ i ∈ s, M.ip (f i) q := by
  rw [← M.ip_star, M.ip_sum,map_sum]
  simp only [M.ip_star]

omit [Fintype K] [DecidableEq K] [DecidableEq E] in
@[simp] theorem Model.ip_zero_left (M : Model E K L) (q : Poly E K) : M.ip 0 q = 0 := by
  simpa using M.ip_smul_left q q 0

omit [Fintype K] [DecidableEq K] [DecidableEq E] in
@[simp] theorem Model.ip_zero (M : Model E K L) (q : Poly E K) : M.ip q 0 = 0 := by
  simpa using M.ip_smul q q 0

theorem mul_band (M : Model E K L) (a : E) (i : K) (hp : p ∈ level E K n b)
    (hq : q ∈ level E K (n+1) c) (h : ¬ |c - b| ≤ (n : ℤ)) :
    M.ip (X (a,i) * p) q = 0 := by
  refine level_induction (P := fun g => M.ip (X (a,i) * g) q = 0)
    (by simp) ?_ ?_ ?_ hp
  · intro f g hf hg; rw [mul_add,M.ip_add_left,hf,hg,add_zero]
  · intro z f hf; rw [mul_smul_comm,M.ip_smul_left,hf,mul_zero]
  intro μ hμ hb r v
  rw [one_box, M.ip_sum_left]
  refine sum_eq_zero fun ν hν => ?_
  by_cases he : Young.total ν = c
  · have hn : ¬Young.Branch μ ν := fun hx => h (branch_band hμ hb he hx)
    rw [mulVec_mulVec, mulVec_mulVec, append_zero i hn,zero_mulVec,
      map_zero,M.ip_zero_left]
  exact level_orthogonal M (in_level _ _ hν rfl) hq he

variable [Nonempty E] (ι : K ↪ E)

theorem derivative_band (a : E) (i : K) (hp : p ∈ level E K n b)
    (hq : q ∈ level E K (n+1) c) (h : ¬ |c - b| ≤ (n : ℤ)) :
    (full ι).ip p (pderiv (a,i) q) = 0 := by
  rw [adjoint_block ι a i (level_casimir hp) (level_casimir hq),
    mul_band _ _ _ hp hq h,mul_zero]

theorem level_adjoint (a : E) (i : K) (hp : p ∈ level E K n b)
    (hq : q ∈ level E K (n+1) c) :
    (full ι).ip p (pderiv (a,i) q) =
      ((Fintype.card E : ℂ) + (↑(c-b) : ℂ)) *
        pairing (evaluate ι p) (fun V => conj (V.val a (ι i)) * evaluate ι q V) := by
  rw [adjoint_block ι a i (level_casimir hp) (level_casimir hq),pairing_factor,
    Int.cast_sub,← add_sub_assoc]
  change _ * pairing (evaluate ι (X (a,i) * p)) (evaluate ι q) = _
  unfold evaluate
  simp only [map_mul,value_X]
  rfl

end QuantumSwitch.Haar
