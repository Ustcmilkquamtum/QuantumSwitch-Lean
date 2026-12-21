import Accuracy.Optimal.Precision.LocalMark

/-!
# Inserting a changed isometry between two chronological cuts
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

namespace Filtration

variable {X : Type} [Fintype X] {F : Filtration X} {s : ℕ}
  {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

structure Site (F : Filtration X) (s : ℕ) (W : Matrix O I ℂ) where
  before : Matrix X I ℂ
  after : Matrix X O ℂ
  isoBefore : beforeᴴ * before = 1
  isoAfter : afterᴴ * after = 1
  prior : F.cut s = before * beforeᴴ
  later : F.cut (s+1) = after * afterᴴ
  ordinary : after * W = before

namespace Site

variable {W : Matrix O I ℂ} (L : F.Site s W)

def insert : Matrix O I ℂ →ₗ[ℂ] CMatrix X where
  toFun D := L.after * D * L.beforeᴴ
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem initial : L.insert W = F.cut s := by
  change L.after * W * L.beforeᴴ = _
  rw [L.ordinary,L.prior]

theorem later_after {t : ℕ} (h : s+1 ≤ t) : F.cut t * L.after = L.after := by
  have hh := F.nest (s+1) t h
  rw [L.later] at hh
  have he := congrArg (· * L.after) hh
  simpa only [Matrix.mul_assoc,L.isoAfter,Matrix.mul_one] using he

theorem before_earlier {t : ℕ} (h : s ≤ t) : L.beforeᴴ * F.cut t = L.beforeᴴ := by
  have hh := F.earlier h
  rw [L.prior] at hh
  have he := congrArg (L.beforeᴴ * ·) hh
  simpa only [← Matrix.mul_assoc,L.isoBefore,Matrix.one_mul] using he

theorem adapted (D : Matrix O I ℂ) : F.Local (s+1) (L.insert D) := by
  intro u h
  change L.after * D * L.beforeᴴ * F.cut u = F.cut u * (L.after * D * L.beforeᴴ)
  rw [Matrix.mul_assoc,L.before_earlier (Nat.le_of_succ_le h),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,L.later_after h]

theorem pull (D : Matrix O I ℂ) :
    F.cut s * L.insert D * F.cut s = L.before * (Wᴴ * D) * L.beforeᴴ := by
  change F.cut s * (L.after * D * L.beforeᴴ) * F.cut s = _
  have he : L.beforeᴴ * L.after = Wᴴ := by
    rw [← L.ordinary,Matrix.conjTranspose_mul,Matrix.mul_assoc,L.isoAfter,Matrix.mul_one]
  rw [Matrix.mul_assoc,Matrix.mul_assoc, L.before_earlier le_rfl,L.prior]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L.beforeᴴ L.after,he]

theorem blind {D : Matrix O I ℂ} (h : Wᴴ * D = 0) : F.Mark s (L.insert D) := by
  refine ⟨L.adapted D,?_⟩
  unfold Blind
  rw [L.pull,h,Matrix.mul_zero,Matrix.zero_mul]

theorem insert_before (D : Matrix O I ℂ) : L.insert D * L.before = L.after * D := by
  change L.after * D * L.beforeᴴ * L.before = _
  rw [Matrix.mul_assoc,L.isoBefore,Matrix.mul_one]

theorem cut_action (D : Matrix O I ℂ) (v : X → ℂ) :
    L.insert D *ᵥ v = L.after *ᵥ (D *ᵥ (L.beforeᴴ *ᵥ v)) := by
  change (L.after * D * L.beforeᴴ) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

theorem weight_action (D : Matrix O I ℂ) (v : X → ℂ) :
    weight (L.insert D *ᵥ v) = weight (D *ᵥ (L.beforeᴴ *ᵥ v)) := by
  rw [L.cut_action,iso_weight L.isoAfter]

theorem insert_commute {A : CMatrix X} {A' : CMatrix O}
    (h : A * L.after = L.after * A') (D : Matrix O I ℂ) :
    A * L.insert D = L.insert (A' * D) := by
  change A * (L.after * D * L.beforeᴴ) = L.after * (A' * D) * L.beforeᴴ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc L.after]

theorem site_blind {A : CMatrix X} {A' : CMatrix O}
    (h : A * L.after = L.after * A') (hA : Wᴴ * A' * W = 0) :
    F.Blind s A := by
  unfold Blind
  have hz := (L.blind (D := A' * W) (by rwa [← Matrix.mul_assoc])).blind
  unfold Blind at hz
  rw [← L.insert_commute h,L.initial,← Matrix.mul_assoc,Matrix.mul_assoc (_ * A),F.earlier (le_refl s)] at hz
  exact hz

end Site
end Filtration

end QuantumSwitch.Accuracy.Optimal.Precision
