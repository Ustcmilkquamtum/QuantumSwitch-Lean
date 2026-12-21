import Accuracy.Optimal.Shared.Auxiliary.HaarAction

/-!
# A common measurement on the Haar polynomial space of bounded degree

The linear embedding preserves every Haar pairing, including pairings
of polynomials of different degrees. Directions and test matrices are
chosen after the embedding and the measurement.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Moments Lower Lower.Frame

open Moments.Layers
variable (T : Type) [Fintype T] [DecidableEq T] (q : ℕ)

abbrev Polys := MvPolynomial.restrictTotalDegree (T × T) ℂ q

abbrev Coords := (fullList T q).Space T

def synthesis : (Coords T q → ℂ) →ₗ[ℂ] Haar.Poly T T where
  toFun v := ∑ i, v i • monomial T q i
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z v := by simp only [Pi.smul_apply,smul_smul,smul_eq_mul,Finset.smul_sum,
    RingHom.id_apply]

theorem represent :
    ∃ B : Polys T q →ₗ[ℂ] (Coords T q → ℂ),
      ∀ p : Polys T q, ∀ U, read (fullRows T q) (B p) U = Haar.value U p.val := by
  let S := synthesis T q
  have hr (p : Polys T q) : p.val ∈ LinearMap.range S := by
    have hp : p.val.totalDegree ≤ q := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (polynomial_span p.val hp)
    exact ⟨v,hv⟩
  let inc := (Polys T q).subtype.codRestrict (LinearMap.range S) hr
  obtain ⟨g,hg⟩ := S.rangeRestrict.exists_rightInverse_of_surjective S.range_rangeRestrict
  let B := g.comp inc
  have he (p : Polys T q) : ∑ i, B p i • monomial T q i = p.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg (inc p))
  refine ⟨B,fun p U => ?_⟩
  rw [← he p,map_sum,read,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,monomial_eval,smul_eq_mul,mul_comm]

variable [Nonempty T]
def evalPoly {T : Type} [Fintype T] [DecidableEq T] {q : ℕ}
    (p : Polys T q) (V : Haar.Frame T) : ℂ := Haar.value V.val p.val

theorem haar_collective :
    ∃ (F : (T × T → ℂ) → CMatrix (Coords T q))
      (V : Polys T q →ₗ[ℂ] (Coords T q → ℂ)), Readout F ∧ ∀ p r : Polys T q,
      overlap (V p) (V r) = Haar.pairing (evalPoly p) (evalPoly r) ∧
      (∀ H : CMatrix T, overlap (V p) (test F (fun K => (H*K).trace) *ᵥ V r) =
        Haar.pairing (evalPoly p) (rightGen H (evalPoly r)) +
          (Fintype.card T * H.trace) * Haar.pairing (evalPoly p) (evalPoly r)) ∧
      ∀ H : CMatrix T, H.IsHermitian → ‖H‖ < 1 →
        overlap (V p) (test F (fun K => Complex.exp (H*K).trace) *ᵥ V r) =
          ((1-H).det⁻¹)^Fintype.card T *
            Haar.pairing (evalPoly p) (fun U => Haar.value (U.val * (1-H)⁻¹) r.val) := by
  obtain ⟨B,hb⟩ := represent T q
  let a := fullRows T q
  let V := (embed a).mulVecLin.comp B
  have hf (p : Polys T q) : field a (B p) = evalPoly p := funext fun U => hb p U.val
  refine ⟨_,V,(layers (fullList T q) T).toReadout,fun p r => ⟨?_,?_,?_⟩⟩
  · simpa only [hf] using! field_pair a (B p) (B r)
  · intro H
    simpa only [hf] using! field_linear a (B p) (B r) H
  · intro H hh hn
    have he (U : CMatrix T) : read a (B r) U = Haar.value U r.val := hb r U
    simpa only [hf,he] using! field_laplace a (B p) (B r) hh hn

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
