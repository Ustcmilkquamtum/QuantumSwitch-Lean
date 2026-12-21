import Accuracy.Optimal.Precision.Survivor
import Accuracy.Optimal.Precision.Carrier

/-!
# A mutable list in one private cell

The shrinking version is used for A and B-Y. For the raw B-X list
only the external exclusion is updated, while the list itself
continues to accept further submissions in every direction.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Young
open scoped MatrixOrder ComplexOrder Kronecker

variable {R : ℕ}

structure Pool (k : ℕ) where
  n : ℕ
  alive : Survivor k

namespace Pool

variable (P : Pool k)

def empty (k : ℕ) : Pool k := ⟨0,Survivor.all k⟩

def cost (R : ℕ) : ℕ := P.n + P.alive.count * R

def active (drop : Bool) := if drop then P.alive.Q else (1 : CMatrix (Fin k))

theorem active_proj (drop : Bool) : IsStarProjection (P.active drop) := by
  cases drop
  · exact IsStarProjection.one _
  · exact P.alive.proj

def support (R : ℕ) (drop : Bool) := retained P.n R (P.active drop)

def carrier (R : ℕ) (drop : Bool) : Carrier (P.support R drop) :=
  Carrier.ofProjection (retained_proj _ _ (P.active_proj drop))

abbrev space (R : ℕ) (drop : Bool) := (P.carrier R drop).space

variable [NeZero k]

def cubature (R : ℕ) : SphereRule (Fin k) (P.n+1) (3*R) :=
  Classical.choice (sphereRule_exists _ _ _)

abbrev Outcome (R : ℕ) := (P.cubature R).Outcome

def next (o : P.Outcome R) : Pool k where
  n := (P.cubature R).nextLen o
  alive := match o with
    | none => P.alive
    | some (_,j) => P.alive.retire ((P.cubature R).sample j)

theorem next_cost (o : P.Outcome R) :
    (P.next o).cost R = P.cost R + 1 := by
  have h := (P.cubature R).nextLen_count o
  rcases o with _|⟨s,j⟩
  · simp only [cost,next]
    simp at h
    omega
  · simp only [cost,next,Survivor.retire,Nat.add_mul,Nat.one_mul]
    simp only [Option.isSome_some,ite_true] at h
    omega

theorem next_active (drop : Bool) (o : P.Outcome R) :
    (P.next o).active drop = (P.cubature R).nextQ drop (P.active drop) o := by
  cases drop <;> rcases o with _|⟨s,j⟩ <;> rfl

def raw (drop : Bool) (o : P.Outcome R) :
    Matrix (Words (P.next o).n (Fin k)) (Fin k × Words P.n (Fin k)) ℂ :=
  (P.cubature R).process (P.active drop) o

theorem raw_complete (hr : 0 < R) (drop : Bool) :
    ∑ o : P.Outcome R, (P.raw drop o)ᴴ * P.raw drop o =
      P.active drop ⊗ₖ P.support R drop :=
  (P.cubature R).process_complete (P.active_proj drop) hr

theorem raw_supported (hr : 0 < R) (drop : Bool) (o : P.Outcome R) :
    (P.next o).support R drop * P.raw drop o = P.raw drop o := by
  rw [support,next_active]
  exact (P.cubature R).process_support drop (P.active_proj drop) hr o

def submit (drop : Bool) (o : P.Outcome R) :
    Matrix ((P.next o).space R drop) (Fin k × P.space R drop) ℂ :=
  ((P.next o).carrier R drop).putᴴ * P.raw drop o *
    ((1 : CMatrix (Fin k)) ⊗ₖ (P.carrier R drop).put)

theorem submit_open (hr : 0 < R) (drop : Bool) (o : P.Outcome R) :
    ((P.next o).carrier R drop).put * P.submit drop o =
    P.raw drop o * ((1 : CMatrix (Fin k)) ⊗ₖ (P.carrier R drop).put) := by
  rw [submit,← Matrix.mul_assoc,← Matrix.mul_assoc,Carrier.image,P.raw_supported hr]

theorem submit_complete (hr : 0 < R) (drop : Bool) :
    ∑ o : P.Outcome R, (P.submit drop o)ᴴ * P.submit drop o =
      P.active drop ⊗ₖ (1 : CMatrix (P.space R drop)) := by
  let E := (1 : CMatrix (Fin k)) ⊗ₖ (P.carrier R drop).put
  have h (o : P.Outcome R) :
      (P.submit drop o)ᴴ * P.submit drop o =
        Eᴴ * ((P.raw drop o)ᴴ * P.raw drop o) * E := by
    rw [← Iso.pull_chain ((P.next o).carrier R drop).iso,submit_open _ hr]
    simp only [E,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [P.raw_complete hr drop]
  simp only [E,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc,Carrier.fixed,Carrier.iso]

end Pool

end QuantumSwitch.Accuracy.Optimal.Precision
