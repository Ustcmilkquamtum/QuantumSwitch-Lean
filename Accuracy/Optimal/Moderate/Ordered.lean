import Accuracy.Optimal.Moderate.Limits

/-! # The estimate uses the same physical filling in either logical order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open Thresholds
variable {R : Thresholds k} {b : Bit}

def readActive (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) : State C :=
  compress C b B.V c (full C p A B b c)

structure GoodOrder (C : Protocol k n) (p ε : ℝ) (A B : Location k n) (b : Bit) : Prop where
  disjoint : Disjoint A.slots B.slots
  upper : ∀ c, weight (readActive C p A B b c) ≤ 2*p
  copies : weight (readActive C p A B b 0 - readActive C p A B b 1) ≤ 10*ε
  err : ∀ c, weight (error C b B.V c (full C p A B b c)) ≤ 2*ε

theorem Correct.forward (hc : Correct C hp hu A B ε) (he : ε ≤ p) (hd : Disjoint A.slots B.slots) :
    GoodOrder C p ε A B 0 :=
  ⟨hd, hc.upper he 0, hc.copies 0, hc.error_bound 0⟩

theorem Correct.reverse (hc : Correct C hp hu A B ε) (he : ε ≤ p) (hd : Disjoint A.slots B.slots)
    (hf : A.slots ∪ B.slots = Finset.univ) : GoodOrder C p ε B A 1 := by
  have hv (c : Bit) : full C p B A 1 c = full C p A B 1 c := by
    rw [full,full,fills_swap p hd hf]
  have hu (c : Bit) : readActive C p B A 1 c = stripped C p A B 1 c := by
    rw [readActive,hv,stripped]
    rfl
  constructor
  · exact hd.symm
  · intro c
    rw [hu]
    exact hc.upper he 1 c
  · rw [hu,hu]
    exact hc.copies 1
  · intro c
    rw [hv]
    exact hc.error_bound 1 c

namespace Limits

variable (H : Limits R n p)

theorem input_read (A B : Location k n) (C : Protocol k n) (b c : Bit) :
    readActive C p A B b c =
      outMap C (Private k) (Fin k) (Lower.Frame.Q b B.V c)ᴴ ((H.setup A B).input C b c) := by
  rw [setup,Placing.regular_input]
  rfl

theorem good_pass (hc : GoodOrder C p ε A B b) (c : Bit) :
    R.PassData (H.setup A B).D H.g H.h (readActive C p A B b c) (2*p)
      (Real.exp (-(k:ℝ))) := by
  classical
  have hw := hc.upper c
  rw [H.input_read] at hw ⊢
  exact R.physical_pass (C := C) (g := H.g) (h := H.h) (H.setup A B) (Q_adjoint_bound b B.V c) b c H.first H.second hw

theorem all_pairs (hc : GoodOrder C p ε A B b) (F : Fin n → Fin n → Prop)
    [DecidableRel F] (hF : ∀ t s, F t s → t ≠ s) :
    Ensemble.array (R.instrument n) (H.setup A B).D F (readActive C p A B b 0) ≤
      H.whole := by
  classical
  have hw := hc.upper 0
  rw [H.input_read] at hw ⊢
  exact (R.physical_whole (C := C) (g := H.g) (h := H.h) (H.setup A B) (Q_adjoint_bound b B.V 0) b 0 H.hh H.hg
    H.first H.second F hF).trans (mul_le_mul_of_nonneg_left
      (scoreCost_mono (by positivity) hw le_rfl le_rfl) (by norm_num))

end Limits

end QuantumSwitch.Accuracy.Optimal.Moderate
