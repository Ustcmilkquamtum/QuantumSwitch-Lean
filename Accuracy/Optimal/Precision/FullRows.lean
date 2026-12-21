import Accuracy.Optimal.Precision.ClipMark
import Accuracy.Optimal.Precision.ClipEntry

/-!
# The four local row operators on the full output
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

open Moments

namespace Filtration

variable {X I : Type} [Fintype X]
    {F : Filtration X} {t : ℕ}

theorem Mark.sum (a : Finset I) {A : I → CMatrix X}
    (h : ∀ i ∈ a, F.Mark t (A i)) : F.Mark t (∑ i ∈ a, A i) := by
  refine ⟨Local.sum _ (fun i hi => (h i hi).after),?_⟩
  unfold Blind
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_eq_zero fun i hi => (h i hi).blind

theorem Mark.scale {A : CMatrix X} (h : F.Mark t A) (z : ℂ) : F.Mark t (z • A) := by
  refine ⟨h.after.scale z,?_⟩
  have hh := h.blind
  unfold Blind at *
  rw [Matrix.mul_smul,Matrix.smul_mul,hh,smul_zero]

end Filtration

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

abbrev atomA := S.markA C a c e s l m 1
abbrev atomB := S.markB C a c e s l m 1

def rowA := (k:ℂ)⁻¹ • ∑ m, S.markA C a c e s l m (columnUnit m)
def rowB := (k:ℂ)⁻¹ • ∑ m, S.markB C a c e s l m (columnUnit m)
def rowClip := (k:ℂ)⁻¹ • ∑ m, S.clipped C a c e s l m (columnUnit m)

theorem rowA_mark (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atA s) (S.rowA C a c e s l) :=
  (Filtration.Mark.sum _ (fun m _ => S.mark_left C a F c e s l m (columnUnit m) h)).scale _

theorem rowB_mark (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atB s) (S.rowB C a c e s l) :=
  (Filtration.Mark.sum _ (fun m _ => S.mark_right C a F c e s l m (columnUnit m) h)).scale _

theorem rowClip_mark (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atA s) (S.rowClip C a c e s l) :=
  (Filtration.Mark.sum _ (fun m _ => S.clip_mark C a F c e s l m (columnUnit m) h)).scale _

theorem rowClip_apply {v : S.Evidence C a → ℂ} (hv : S.screen C a *ᵥ v = v) :
    S.screen C a *ᵥ (S.rowA C a c e s l *ᵥ v) = S.rowClip C a c e s l *ᵥ v := by
  simp only [rowA,rowClip,Matrix.smul_mulVec,Matrix.sum_mulVec,Matrix.mulVec_smul,
    Matrix.mulVec_sum,clipped_at _ _ _ _ _ _ _ _ _ hv]

theorem marks_commute (t : Fin q) (g : Pair k) :
    S.markA C a c e s l m Z * S.atomB C a c e t l g =
      S.atomB C a c e t l g * S.markA C a c e s l m Z := by
  rw [atomB,markA,markB,attach_mul,attach_mul,Matrix.one_mul,Matrix.mul_one,
    (S.staged C a).marks_independent (S.remembered C a) S.B c e s t l g m]

theorem atomA_commute (t : Fin q) (g : Pair k) :
    S.atomA C a c e s l m * S.markB C a c e t l g Z =
      S.markB C a c e t l g Z * S.atomA C a c e s l m := by
  rw [atomA,markA,markB,attach_mul,attach_mul,Matrix.one_mul,Matrix.mul_one,
    (S.staged C a).marks_independent (S.remembered C a) S.B c e s t l g m]

theorem rowA_commute (t : Fin q) :
    S.rowA C a c e s l * S.atomB C a c e t l m =
      S.atomB C a c e t l m * S.rowA C a c e s l := by
  simp only [rowA,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,marks_commute]

theorem rowB_commute (t : Fin q) :
    S.atomA C a c e s l m * S.rowB C a c e t l =
      S.rowB C a c e t l * S.atomA C a c e s l m := by
  simp only [rowB,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,atomA_commute]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
