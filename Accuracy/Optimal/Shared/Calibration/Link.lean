import Accuracy.Optimal.Shared.Calibration.Far
import Accuracy.Optimal.Shared.Calibration.EdgeCost

/-! # Link estimates and their union at one level -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame Gaussian

variable {k n j : ℕ} [NeZero k] [NeZero n] {c : ℝ} {P Q : Cuts k n}
  {Ω : Set (Orient (Pair k) n)}

def link (j : ℕ) (P Q : Cuts k n) (a d : Fin n) :=
  if j = 0 then response P a d else increment P Q a d

def rate (j : ℕ) := 30000 * step j

def cost (k n j : ℕ) := 16*notice k n (rate j)

def debt (n j : ℕ) := rate j * (spread n * magnitude n j)

theorem link_bound (hΩ : ∀ p ∈ Ω, Robust c p)
    (hP : Admissible c P) (hQ : Admissible c Q) (a d : Fin n)
    (h : ‖P-Q‖ ≤ 3*step j) :
    Continuous (link j P Q a d) ∧ Control Ω (link j P Q a d) (rate j) ∧
    ∀ p, ‖link j P Q a d p‖ ≤ k^2*rate j := by
  have hs := step_pos j
  by_cases hj : j = 0
  · subst j
    simp only [link,ite_true,rate,step_zero,mul_one]
    refine ⟨response_continuous hP a d,(response_control hΩ hP a d).mono (by norm_num),?_⟩
    intro p
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (NeZero.one_le : 1 ≤ k)
    exact ((response_le hP _ _ _).trans (resolvent_norm _ hP)).trans (by nlinarith)
  rw [link,ite_eq_right hj]
  refine ⟨(response_continuous hP _ _).sub (response_continuous hQ _ _),
    (increment_control hΩ hP hQ a d).mono (by unfold rate; linarith),?_⟩
  intro p
  refine (increment_le hP hQ a d p).trans ?_
  unfold rate
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ)),
    mul_nonneg (sq_nonneg (k:ℝ)) hs.le]

def LinkOK (j : ℕ) (P Q : Cuts k n) (a d : Fin n) (p : Orient (Pair k) n) :=
  ‖P-Q‖ ≤ 3 * step j → Parts (centerAt (link j P Q a d) p) (cost k n j) (debt n j)

def Level (j : ℕ) (s t : Finset (Cuts k n)) (p : Orient (Pair k) n) : Prop :=
  ∀ P ∈ s, ∀ Q ∈ t, ∀ a d, LinkOK j P Q a d p

theorem level_tail (hΩ : MeasurableSet Ω)
    (hw : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-1024*k))
    (h : ∀ p ∈ Ω, Robust c p) {s t : Finset (Cuts k n)}
    (hs : Grid c j s) (ht : Grid c (j-1) t) :
    (draws (Pair k) n).real {p | p ∈ Ω ∧ ¬ Level j s t p} ≤ Real.exp (-4*(k:ℝ)^2) := by
  let fail := fun z : Cuts k n × Cuts k n × Fin n × Fin n =>
    {p | p ∈ Ω ∧ ¬ LinkOK j z.1 z.2.1 z.2.2.1 z.2.2.2 p}
  refine (union_bound (s:=edges s t) fail ?_ ?_).trans (edge_cost NeZero.one_le hs ht)
  · rintro p hp ⟨hp',hn⟩
    apply hn
    intro P hP Q hQ a d
    by_contra hbad
    exact hp (P,Q,a,d) (by simp [edges,hP,hQ]) ⟨hp',hbad⟩
  rintro ⟨P,Q,a,d⟩ hz
  simp only [edges,Finset.mem_product,Finset.mem_univ,and_true] at hz
  by_cases he : ‖P-Q‖ ≤ 3 * step j
  · obtain ⟨hf,hc,hu⟩ := link_bound h (hs.valid P hz.1) (ht.valid Q hz.2) a d he
    have hm : 0 < magnitude n j := by unfold magnitude; positivity
    have hb : 0 < rate j := mul_pos (by norm_num) (step_pos _)
    refine (measureReal_mono ?_).trans (far_bound hm hΩ hw hf hc hb hu)
    exact fun _ hy => ⟨hy.1,fun hh => hy.2 (fun _ => hh)⟩
  simp [fail,LinkOK,he]
  positivity

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
