import Accuracy.Optimal.Moments.HaarGram
import Accuracy.Lower.Frame.MatrixBounds

/-!
# The Haar image and its infinitesimal action

One common column coefficient space works for a whole vector with any
finite output. No assumption on the number of multiplicities is used.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Layers
open QIT Matrix MeasureTheory Shared Lower Lower.Frame
open scoped ComplexConjugate MatrixOrder ComplexOrder

variable {L : Layers} {T : Type} [Fintype T] [DecidableEq T] (a : L.Rows T)
  {X Y : Type}

omit [DecidableEq T] in
theorem readAt_diag (A : CMatrix T)
    (M : ∀ i, CMatrix (L.Piece T i)) (i : L.labels) (b : L.Piece T i) :
    (readAt a A * L.diag M) () ⟨i,b⟩ =
      (power (L.degree i) A * M i) (a i) b := by
  rw [Matrix.mul_apply,Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [L.diag_same,Matrix.mul_apply,readAt,Matrix.of_apply]
  · intro j _ h
    simp [L.diag_ne M h]
  · simp

omit [DecidableEq T] in
theorem readAt_mul (A B : CMatrix T) :
    readAt a (A*B) = readAt a A * L.action B := by
  ext ⟨⟩ ⟨i,b⟩
  rw [action, readAt_diag, power_mul]
  rfl

def sample (M : Matrix (L.Space T) X ℂ) (A : CMatrix T) (x : X) : ℂ :=
  (readAt a A * M) () x

def onFrame (M : Matrix (L.Space T) X ℂ) (V : Haar.Frame T) : X → ℂ :=
  sample a M V.val

def pack [Nonempty T] (M : Matrix (L.Space T) X ℂ) : L.Space T × X → ℂ :=
  fun i => (embed a * M) i.1 i.2

omit [DecidableEq T] in
theorem sample_mul (M : Matrix (L.Space T) X ℂ) (A B : CMatrix T) :
    sample a M (A*B) = sample a (L.action B * M) A := by
  funext x
  rw [sample,readAt_mul,Matrix.mul_assoc]
  rfl

omit [DecidableEq T] in
theorem sample_output [Fintype X] (M : Matrix (L.Space T) X ℂ)
    (A : CMatrix T) (B : Matrix Y X ℂ) :
    sample a (M * Bᵀ) A = B *ᵥ sample a M A := by
  funext y
  rw [sample,← Matrix.mul_assoc,Matrix.mul_apply, Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable [Nonempty T]

theorem readAt_regular (p : L.Space T) :
    Haar.Regular (fun V : Haar.Frame T => readAt a V.val () p) :=
  cell_regular _ _

theorem readAt_deriv (i j : T) (p : L.Space T) (V : Haar.Frame T) :
    Haar.D i j (fun W : Haar.Frame T => readAt a W.val () p) V =
      (readAt a V.val * L.gen (Matrix.single i j 1)) () p := by
  rcases p with ⟨x,b⟩
  rw [gen, readAt_diag]
  exact cell_collective (a x) b i j V

theorem onFrame_regular (M : Matrix (L.Space T) X ℂ) (x : X) :
    Haar.Regular (fun V => onFrame a M V x) := by
  simp only [onFrame,sample,Matrix.mul_apply]
  exact Haar.Regular.sum _ fun p _ => (readAt_regular a p).mul (Haar.Regular.const _)

theorem onFrame_deriv (M : Matrix (L.Space T) X ℂ) (i j : T) (x : X) :
    Haar.D i j (fun V => onFrame a M V x) =
      fun V => onFrame a (L.gen (Matrix.single i j 1) * M) V x := by
  funext V
  let f (p : L.Space T) (U : Haar.Frame T) := readAt a U.val () p * M p x
  have hd (p : L.Space T) :=
    ((readAt_regular a p).hasD i j).mul_const (M p x)
  have hh := (Haar.HasD.sum Finset.univ (fun p _ => hd p)).deriv
  change Haar.D i j (fun U => ∑ p, f p U) V = _
  rw [show Haar.D i j (fun U => ∑ p, f p U) = _ from hh]
  simp only [readAt_deriv,onFrame,sample,← Matrix.mul_assoc]
  rfl

theorem scalar_pair (u v : L.Space T → ℂ) :
    overlap (embed a *ᵥ u) (embed a *ᵥ v) =
      Haar.pairing (fun V => (readAt a V.val *ᵥ u) ()) (fun V => (readAt a V.val *ᵥ v) ()) := by
  have h : overlap (embed a *ᵥ u) (embed a *ᵥ v) = overlap u (gram a *ᵥ v) := by
    rw [← embed_gram,← Matrix.mulVec_mulVec,adjoint_pair (embed a)ᴴ,
      Matrix.conjTranspose_conjTranspose]
  rw [h,gram]
  change star u ⬝ᵥ (meanMat _ _ *ᵥ v) = _
  rw [meanMat_form (readGram_int a),Haar.pairing]
  apply integral_congr_ae
  filter_upwards with V
  change overlap u (readGram a V *ᵥ v) = _
  rw [readGram,← Matrix.mulVec_mulVec,adjoint_pair (readAt _ _)ᴴ,
    Matrix.conjTranspose_conjTranspose]
  simp [overlap]

theorem pack_weight [Fintype X] (M : Matrix (L.Space T) X ℂ) :
    weight (pack a M) = ∫ V, weight (onFrame a M V) ∂unitaryHaarMeasure := by
  rw [weight_prod_right]
  unfold weight
  have hi (x : X) : Integrable (fun V => ‖onFrame a M V x‖^2) unitaryHaarMeasure :=
    ((onFrame_regular a M x).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun x _ => hi x]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := scalar_pair a (fun i => M i x) (fun i => M i x)
  rw [overlap_self,Haar.pairing_sq] at h
  exact Complex.ofReal_injective h

end QuantumSwitch.Accuracy.Optimal.Moments.Layers
