import QuantumSwitch.Circuits.Single
import QuantumSwitch.Channels.Switch

/-!
# A code and its orthogonal complement

A deterministic decoder is defined on the *whole* larger system. The
larger-system extension of a channel first measures whether its input is
in the code. In particular the extension of the identity is a pinching.

Source: arXiv:2611.10615v5, Proposition S2.5.
-/

open QIT Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Code

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] (V : ReferenceIsometry a b)

def perp : CMatrix b := 1 - V.matrix * V.matrixᴴ

@[simp] theorem perp_adjoint : (perp V)ᴴ = perp V := by
  simp [perp, Matrix.conjTranspose_mul]

@[simp] theorem perp_mul : perp V * V.matrix = 0 := by
  simp [perp, Matrix.sub_mul, Matrix.mul_assoc, V.isometry]

@[simp] theorem adjoint_perp : V.matrixᴴ * perp V = 0 := by
  simpa only [Matrix.conjTranspose_mul, perp_adjoint, Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose (perp_mul V)

@[simp] theorem perp_idem : perp V * perp V = perp V := by
  calc
    _ = perp V * (1 - V.matrix * V.matrixᴴ) := rfl
    _ = perp V := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      perp_mul, Matrix.zero_mul, sub_zero]

def compress : MatrixMap b a := MatrixMap.ofKraus (fun _ : Unit => V.matrixᴴ)

def outside : MatrixMap b b := MatrixMap.ofKraus (fun _ : Unit => perp V)

@[simp] theorem compress_apply (ρ : CMatrix b) :
    compress V ρ = V.matrixᴴ * ρ * V.matrix := by simp [compress, MatrixMap.ofKraus]

@[simp] theorem outside_apply (ρ : CMatrix b) :
    outside V ρ = perp V * ρ * perp V := by simp [outside, MatrixMap.ofKraus]

theorem compress_cp : MatrixMap.IsCompletelyPositive (compress V) :=
  MatrixMap.ofKraus_completelyPositive _

theorem outside_cp : MatrixMap.IsCompletelyPositive (outside V) :=
  MatrixMap.ofKraus_completelyPositive _

theorem total (ρ : CMatrix b) :
    (compress V ρ).trace + (outside V ρ).trace = ρ.trace := by
  rw [compress_apply, outside_apply, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (perp V),
    perp_idem, ← Matrix.trace_add, ← Matrix.add_mul, perp, add_sub_cancel, Matrix.one_mul]

private def branches (F : Channel a c) (G : Channel b c) : MatrixMap b c :=
  F.map.comp (compress V) + G.map.comp (outside V)

private theorem branches_cp (F : Channel a c) (G : Channel b c) :
    MatrixMap.IsCompletelyPositive (branches V F G) := by
  have e : MatrixMap.choi (branches V F G) = MatrixMap.choi (F.map.comp (compress V)) +
      MatrixMap.choi (G.map.comp (outside V)) := by ext; rfl
  rw [MatrixMap.IsCompletelyPositive, e]
  exact Matrix.PosSemidef.add
    (MatrixMap.isCompletelyPositive_comp _ _ F.completelyPositive (compress_cp V))
    (MatrixMap.isCompletelyPositive_comp _ _ G.completelyPositive (outside_cp V))

/-- An arbitrary known operation at each of the two outcomes. -/
def route (F : Channel a c) (G : Channel b c) : Channel b c where
  map := branches V F G
  completelyPositive := branches_cp V F G
  tracePreserving := by
    intro ρ
    rw [branches, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Matrix.trace_add, F.tracePreserving _, G.tracePreserving _, total]
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (branches_cp V F G)

theorem route_apply (F : Channel a c) (G : Channel b c) (ρ : CMatrix b) :
    (route V F G).map ρ = F.map (compress V ρ) + G.map (outside V ρ) := rfl

abbrev encode : Channel a b := Channel.ofReferenceIsometry V

theorem encode_apply (ρ : CMatrix a) :
    (encode V).map ρ = V.matrix * ρ * V.matrixᴴ :=
  MatrixMap.ofReferenceIsometry_apply _ _

def decode (τ : State a) : Channel b a :=
  route V (Channel.idChannel a) (Channel.replacer τ)

theorem decode_apply (τ : State a) (ρ : CMatrix b) :
    (decode V τ).map ρ = V.matrixᴴ * ρ * V.matrix + (perp V * ρ).trace • τ.matrix := by
  rw [decode, route_apply, Circuit.id_apply, Channel.replacer_map, compress_apply, outside_apply,
    Matrix.trace_mul_cycle, perp_idem]

@[simp] theorem decode_encode (τ : State a) (ρ : CMatrix a) :
    (decode V τ).map ((encode V).map ρ) = ρ := by
  rw [decode_apply, encode_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, V.isometry,
    Matrix.one_mul, Matrix.mul_assoc, V.isometry, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, perp_mul]
  simp

/-- The full-space channel implemented with a single small-space query. -/
def wrap (A : Channel a a) : Channel b b :=
  route V ((encode V).comp A) (Channel.idChannel b)

theorem wrap_apply (A : Channel a a) (ρ : CMatrix b) :
    (wrap V A).map ρ = (encode V).map (A.map (compress V ρ)) + outside V ρ := by
  rw [wrap, route_apply, Circuit.id_apply]
  rfl

theorem pinching (ρ : CMatrix b) :
    (wrap V (Channel.idChannel a)).map ρ =
      (V.matrix * V.matrixᴴ) * ρ * (V.matrix * V.matrixᴴ) + perp V * ρ * perp V := by
  rw [wrap_apply, Circuit.id_apply, encode_apply, compress_apply, outside_apply]
  simp only [Matrix.mul_assoc]

end QuantumSwitch.Code
