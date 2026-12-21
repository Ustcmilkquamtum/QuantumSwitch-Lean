import Accuracy.Lower.Frame.Columns
import Accuracy.Lower.Frame.Orthogonal

/-!
# Registers and rotated records for the large-budget experiment

A tag is a pair of orientations. The physical tag is retained in the
visible channel, while the auxiliary test label will range independently
over the same set. Each tag has four sectors of dimension 2k. Sectors 0
and 1 form the input code. The visible frame sectors are 0, 2 and 3.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

abbrev Tag (K : ℕ) := Fin K × Fin K
abbrev Face (k : ℕ) := Haar.Frame (Pair k)
abbrev Angles (k K : ℕ) := Fin K → Face k
abbrev Links (k K : ℕ) := Tag K → Basis k
abbrev Code (k K : ℕ) := Tag K × Bit × Data k
abbrev Port (k K : ℕ) := Tag K × Fin 4 × Data k
abbrev Raw (k : ℕ) := Record k ⊕ Unit
abbrev Reset (k K : ℕ) := Option (Port k K)
abbrev Env (k K : ℕ) := Reset k K × Raw k
abbrev Active (k K : ℕ) := Raw k → Matrix (Port k K) (Code k K) ℂ
abbrev Box (k K : ℕ) := Env k K → CMatrix (Port k K)
abbrev Device (k K : ℕ) := Register.of (Port k K)

def angle (a : Tag K) (c : Bit) : Fin K := if c = 0 then a.1 else a.2

@[simp] theorem angle_zero (a : Tag K) : angle a 0 = a.1 := rfl
@[simp] theorem angle_one (a : Tag K) : angle a 1 = a.2 := rfl

@[simp] theorem card_port (k K : ℕ) : Fintype.card (Port k K) = 8*K^2*k := by
  simp [Port, Data, Tag, Bit]
  ring

/-- The physical metric has row (x,i) and column (y,j). The earlier
frame construction stored these entries with row (x,y) and column (i,j). -/
def metric (G : Geometry k) : CMatrix (Pair k) :=
  Matrix.of fun r s => G.Z (r.1,s.1) (r.2,s.2)

def linkMetric (G : Geometry k) (O : Angles k K) (a : Tag K) : CMatrix (Pair k) :=
  (O a.1).val * metric G * (O a.2).valᴴ

/-- The private rotation is Wᵀ = Oᴴ. -/
def rotated (G : Geometry k) (U : Face k) (c : Bit) (p : Pair k) : Record k → ℂ :=
  ∑ r : Pair k, conj (U.val p r) • G.recVec c r.1 r.2

theorem rotated_same (G : Geometry k) (U : Face k) (c : Bit) (p q : Pair k) :
    overlap (rotated G U c p) (rotated G U c q) = if p = q then 1 else 0 := by
  have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have he := congrArg (fun M => M p q) hu
  simp only [rotated, overlap_sum_left, overlap_sum_right, overlap_smul_left,
    overlap_smul_right, Geometry.rec_same, starRingEnd_self_apply, Prod.mk.eta]
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_comm] using he

theorem rotated_cross (G : Geometry k) (O : Angles k K) (a : Tag K) (p q : Pair k) :
    overlap (rotated G (O a.1) 0 p) (rotated G (O a.2) 1 q) =
      linkMetric G O a p q := by
  simp only [rotated, overlap_sum_left, overlap_sum_right, overlap_smul_left,
    overlap_smul_right, Geometry.rec_cross, starRingEnd_self_apply, linkMetric,
    Matrix.mul_apply, Matrix.conjTranspose_apply, metric, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem rotated_recover (G : Geometry k) (U : Face k) (c : Bit) (p : Pair k)
    (e : Record k) : (G.R *ᵥ rotated G U c p) e =
      if e.1 = c then U.valᴴ e.2 p else 0 := by
  rcases e with ⟨d,r⟩
  simp only [rotated, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Geometry.rec_recover, Prod.mk.eta, Prod.mk.injEq]
  by_cases h : d = c <;> simp [h, mul_ite]

/-- Unitary frames on the raw 2k-dimensional middle wire. -/
structure Frames (k K : ℕ) where
  U : Basis k
  VA : Basis k
  VB : Basis k
  T : Links k K

end QuantumSwitch.Accuracy.Optimal.Precision
