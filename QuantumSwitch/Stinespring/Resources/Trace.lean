import QuantumSwitch.Stinespring.Resources.Routing
import QuantumSwitch.Channels.Dephase

/-!
# Auxiliary trace and count dephasing

Only the count of zero flags is forgotten. Coherence between every two
flag words with the same count is retained exactly, since their auxiliary
isometries coincide. This is an equality on the entire prepared sample
bank before either retrieval.
-/

namespace QuantumSwitch.Resource

open QIT Matrix Wires

noncomputable section

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (V₀ V : ReferenceIsometry T Z) {n : ℕ}

def prepare (ρ : State T) (n : ℕ) : Channel Unit (Words n T × Memory n Z) :=
  (Channel.ofReferenceIsometry (prepareIso V₀ n)).comp
    (stock ((Words.productState ρ n).prod (Words.productState ρ n)))

def discardAux (Z : Type) [Fintype Z] [DecidableEq Z] (n : ℕ) :
    Channel (Flags n × Pair n Z) (Memory n Z) :=
  (Channel.traceOutRight (Memory n Z) (Words n Z)).comp
    (Channel.reindex (Equiv.prodAssoc (Flags n) (Words n Z) (Words n Z)).symm)

def finish (Z : Type) [Fintype Z] [DecidableEq Z] (n : ℕ) :
    Channel (Words n Z × Memory n Z) (Memory n Z) :=
  (dephase (fun p : Memory n Z => count p.1)).comp
    ((discardAux Z n).comp (Channel.reindex (restore n Z)))

theorem discardAux_entry (X : CMatrix (Flags n × Pair n Z)) (x y : Flags n)
    (u v : Words n Z) :
    (discardAux Z n).map X (x,u) (y,v) = ∑ w, X (x,u,w) (y,v,w) := by
  rw [discardAux, Wires.comp_map, reindex_map]
  rfl

theorem op_trace (ρ : State (Words n T)) (x y : Flags n) (u v : Words n Z)
    (h : zeros x = zeros y) :
    (∑ w, (outputOp V₀ V x * (ρ.prod ρ).matrix * (outputOp V₀ V y)ᴴ) (u,w) (v,w)) =
      ((data V₀ V x).matrix * ρ.matrix * (data V₀ V y).matrixᴴ) u v := by
  rw [outputOp, outputOp, auxiliary_eq V₀ V h,
    show (ρ.prod ρ).matrix = Matrix.kronecker ρ.matrix ρ.matrix from rfl]
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  change (∑ w, ((data V₀ V x).matrix * ρ.matrix * (data V₀ V y).matrixᴴ) u v *
    ((auxiliary V₀ V y).matrix * ρ.matrix * (auxiliary V₀ V y).matrixᴴ) w w) = _
  rw [← Finset.mul_sum]
  have ht := (auxiliary V₀ V y).trace_apply_block ρ.matrix
  rw [ρ.trace_eq_one] at ht
  exact (congrArg (_ * ·) ht).trans (mul_one _)

def blockCoefficient (ρ : State T) (x y : Flags n) (u v : Words n Z) : ℂ :=
  (Fintype.card (Flags n) : ℂ)⁻¹ * ((data V₀ V x).matrix *
    (Words.productState ρ n).matrix * (data V₀ V y).matrixᴴ) u v

theorem prepared_entry (ρ : State T) (x y : Flags n) (u v : Words n Z) :
    (finish Z n).map
      (((Channel.ofReferenceIsometry (power V n)).prod (Channel.idChannel (Memory n Z))).map
        ((prepare V₀ ρ n).map 1)) (x,u) (y,v) =
      if zeros x = zeros y then blockCoefficient V₀ V ρ x y u v else 0 := by
  rw [prepare, Wires.comp_map, stock_unit, finish, Wires.comp_map, Wires.comp_map,
    routed_map, dephase_entry]
  simp only [count_eq]
  by_cases h : zeros x = zeros y
  · rw [ite_eq_left h, ite_eq_left h, discardAux_entry]
    simp_rw [coherent_sandwich]
    rw [← Finset.mul_sum, op_trace V₀ V _ x y u v h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

end

end QuantumSwitch.Resource
