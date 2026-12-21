import Accuracy.Optimal.Shared.Auxiliary.Measurement
import Accuracy.Optimal.Moments.Expansion

/-! # Right translation and its generator on the embedded Haar polynomials -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Moments Lower Lower.Frame

open Moments.Layers

variable {L : Layers} {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (a : L.Rows T)
    (u v : L.Space T → ℂ)

def read (v : L.Space T → ℂ) (U : CMatrix T) : ℂ := (readAt a U *ᵥ v) ()

def field (v : L.Space T → ℂ) (V : Haar.Frame T) : ℂ := read a v V.val

theorem field_pair :
    overlap (embed a *ᵥ u) (embed a *ᵥ v) = Haar.pairing (field a u) (field a v) :=
  scalar_pair a u v

omit [DecidableEq T] [Nonempty T] in
theorem read_translate (U A : CMatrix T) :
    read a (L.action A *ᵥ v) U = read a v (U*A) := by
  rw [read,read,readAt_mul,Matrix.mulVec_mulVec]

theorem field_unit (i j : T) :
    field a ((L.rep T).unit i j *ᵥ v) = Haar.D i j (field a v) := by
  let M : Matrix (L.Space T) Unit ℂ := Matrix.of (fun b _ => v b)
  have hf (N : Matrix (L.Space T) Unit ℂ) :
      (fun U => onFrame a N U ()) = field a (fun i => N i ()) := rfl
  have h := onFrame_deriv a M i j ()
  rw [hf,hf] at h
  exact h.symm

def rightGen (H : CMatrix T) (f : Haar.Frame T → ℂ) (V : Haar.Frame T) : ℂ :=
  ∑ i, ∑ j, H i j * Haar.D i j f V

theorem field_gen (H : CMatrix T) :
    field a (L.gen H *ᵥ v) = rightGen H (field a v) := by
  have hg : L.gen H = ∑ i, ∑ j, H i j • (L.rep T).unit i j := (generator_sum (L.rep T) H).symm
  rw [hg]
  funext V
  simp only [rightGen,← field_unit,field,read,Matrix.sum_mulVec,Matrix.smul_mulVec,
    Matrix.mulVec_sum,Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem field_laplace {H : CMatrix T} (hh : H.IsHermitian) (hn : ‖H‖ < 1) :
    overlap (embed a *ᵥ u)
      (test L.measureEffect (fun K => Complex.exp (H*K).trace) *ᵥ (embed a *ᵥ v)) =
      ((1-H).det⁻¹)^Fintype.card T *
      Haar.pairing (field a u) (fun V => read a v (V.val * (1-H)⁻¹)) := by
  rw [(layers L T).laplace _ hh hn,Matrix.smul_mulVec,overlap_smul_right]
  change _ * overlap _ (L.action _ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec,← (embed_action a _).eq,← Matrix.mulVec_mulVec,field_pair]
  exact congrArg (fun f => ((1-H).det⁻¹)^Fintype.card T * Haar.pairing (field a u) f)
    (show field a (L.action (1-H)⁻¹ *ᵥ v) = _ from funext fun V => read_translate a v V.val _)

theorem field_linear (H : CMatrix T) :
    overlap (embed a *ᵥ u)
      (test L.measureEffect (fun K => (H*K).trace) *ᵥ (embed a *ᵥ v)) =
      Haar.pairing (field a u) (rightGen H (field a v)) +
        (Fintype.card T * H.trace) * Haar.pairing (field a u) (field a v) := by
  rw [(layers L T).linear,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    overlap_add_right,overlap_smul_right]
  change overlap _ (L.gen _ *ᵥ _) + _ = _
  rw [Matrix.mulVec_mulVec,← (embed_gen a _).eq,← Matrix.mulVec_mulVec,field_pair,field_gen,field_pair]

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
