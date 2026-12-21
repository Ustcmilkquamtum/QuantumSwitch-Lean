import Accuracy.Optimal.Moments.PolyK

/-! # Exact integration by parts for a polynomial in the collective symbol -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {T I J U : Type} [Fintype T] [DecidableEq T] {f g : CMatrix T → ℂ}

def gramMean (f : CMatrix T → ℂ) := ∫ x, f (collectiveK x) ∂standard (T × T)

def Integrated (i j : T) (f : CMatrix T → ℂ) : Prop :=
  Algebraic f ∧ ∃ g, GramDiff i j f g ∧
    Integrable (fun x => g (collectiveK x)) (standard (T × T)) ∧
    gramMean (fun K => K j i * f K) = Fintype.card T * delta j i * gramMean f + gramMean g

variable {i j : T}

theorem Integrated.power (i j : T) (n : ℕ) (u v : Words n T) :
    Integrated i j (fun K => Moments.power n K u v) := by
  refine ⟨Algebraic.power_entry _ _,_,diff_power i j u v,
    ((rawGram_int n).right (collectiveOp n (Matrix.single i j 1))) u v,?_⟩
  have h := rawMarked_mean i j n
  rw [collectiveB,← meanMat_right (rawGram_int n)] at h
  exact congrArg (fun M => M u v) h

theorem Integrated.scale (z : ℂ) (h : Integrated i j f) :
    Integrated i j (fun K => f K * z) := by
  obtain ⟨hf,g,hg,hi,he⟩ := h
  refine ⟨hf.mul (Algebraic.const z),fun K => g K*z,fun K => (hg K).mul_const z,
    hi.mul_const z,?_⟩
  unfold gramMean at he ⊢
  simp only [← mul_assoc,integral_mul_const,he,add_mul]

theorem Integrated.sum [Fintype I] (F : I → CMatrix T → ℂ) (h : ∀ a, Integrated i j (F a)) :
    Integrated i j (fun K => ∑ a, F a K) := by
  choose G hG hi he using fun a => (h a).2
  refine ⟨Algebraic.sum _ (fun a => (h a).1),fun K => ∑ a, G a K,
    fun K => HasDerivAt.fun_sum (fun a _ => hG a K),integrable_finsetSum _ (fun a _ => hi a),?_⟩
  unfold gramMean at he ⊢
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => ((Algebraic.entry j i).mul (h a).1).gram_int),
    integral_finsetSum _ (fun a _ => (h a).1.gram_int),
    integral_finsetSum _ (fun a _ => hi a),Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => he a)

theorem Algebraic.ibp (hf : Algebraic f) (hg : GramDiff i j f g) :
    gramMean (fun K => K j i * f K) = Fintype.card T * delta j i * gramMean f + gramMean g := by
  obtain ⟨_,r,hr,_,he⟩ := Algebraic.word_induction (P := Integrated i j)
    (Integrated.power i j) (fun z _ h => h.scale z) Integrated.sum hf
  rwa [show r = g from funext fun K => (hr K).unique (hg K)] at he

end QuantumSwitch.Accuracy.Optimal.Moments
