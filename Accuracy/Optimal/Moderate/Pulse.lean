import Accuracy.Optimal.Moderate.WatchedGram

/-!
# Orthogonality indexed by the last changed slot

A pulse is an earlier vector at every later time and is orthogonal
to every history unchanged from the specified time onwards.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

namespace Flow

variable [NeZero k] {F G H I : Flow M C}

abbrev finish (M : Machine k n) (C : Protocol k n) (D : Fin n → Geometry k) :=
  Ensemble.run M C D n

def magnitude (D : Fin n → Geometry k) (F : Flow M C) := weight (F (finish M C D))

structure Pulse (D : Fin n → Geometry k) (b : Base (Wire k) (Private k) n)
    (s : Fin n) (F : Flow M C) : Prop where
  early : ∀ {t : Fin n}, s < t → Early D b t F
  vanishes : ∀ {G : Flow M C}, Early D b s G →
    overlap (G (finish M C D)) (F (finish M C D)) = 0

namespace Pulse

theorem sum {L : Type} (J : Finset L) {U : L → Flow M C}
    (h : ∀ j ∈ J, Pulse D b s (U j)) : Pulse D b s (∑ j ∈ J, U j) := by
  refine ⟨fun ht => Matched.sum J (fun j hj => (h _ hj).early ht),?_⟩
  intro G e
  simp only [Finset.sum_apply,overlap_sum_right]
  exact Finset.sum_eq_zero fun j hj => (h _ hj).vanishes e

theorem smul (h : Pulse D b s F) (z : ℂ) : Pulse D b s (z • F) := by
  refine ⟨fun ht => (h.early ht).smul z,?_⟩
  intro G e
  rw [Pi.smul_apply,overlap_smul_right,h.vanishes e,mul_zero]

theorem orthogonal (h : Pulse D b s F) (e : Pulse D b t G) (ht : s ≠ t) :
    overlap (F (finish M C D)) (G (finish M C D)) = 0 := by
  rcases lt_or_gt_of_ne ht with hst|hts
  · exact e.vanishes (h.early hst)
  · rw [overlap_flip,h.vanishes (e.early hts),map_zero]

theorem total (J : Finset (Fin n)) {U : Fin n → Flow M C}
    (h : ∀ t ∈ J, Pulse D b t (U t)) :
    magnitude D (∑ t ∈ J, U t) = ∑ t ∈ J, magnitude D (U t) := by
  rw [magnitude,Finset.sum_apply]
  exact weight_sum _ _ (fun _ hi _ hj e => (h _ hi).orthogonal (h _ hj) e)

theorem tested {e : M.Event} {d : Bit} {p : ℝ} {W : Basis k}
    (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W) (he : Announces e s d)
    (hF : F ∈ watched C D b s e d) (ht : ∀ t : Fin n, s < t → Early D b t F)
    (q : Pair k) : Pulse D b s (centered (half s) q F) :=
  ⟨fun h => (centered_local (t := s) (Nat.lt_succ_self _) q).keeps h (ht _ h),
    fun h => centered_early hp hb s.isLt le_rfl he h hF q⟩

theorem changed (h : Matched D b s K F G) (hz : innerStep (b.family s) K = 0)
    (he : ∀ t : Fin n, s < t → Early D b t F) : Pulse D b s F :=
  ⟨fun ht => he _ ht,fun hg => h.orthogonal hg hz s.isLt.le le_rfl⟩

end Pulse

theorem extend_mass (h : overlap (F (finish M C D)) (G (finish M C D)) = 0) :
    magnitude D F ≤ magnitude D (F+G) := by
  rw [magnitude,magnitude,Pi.add_apply,weight_add_orthogonal h]
  exact le_add_of_nonneg_right (weight_nonneg _)

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
