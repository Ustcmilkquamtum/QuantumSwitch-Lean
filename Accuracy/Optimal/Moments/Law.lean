import Accuracy.Optimal.Moments.Expectation
import Accuracy.Optimal.Moments.Instances

/-! # The common Gaussian tests on sums and spectator extensions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open Matrix QIT Shared Gaussian Lower Lower.Frame
open scoped Kronecker MatrixOrder ComplexOrder
variable {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]

theorem homogeneous_law (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    Law (homogeneous T n) (collectiveEffect n) :=
  ⟨fun _ => Matrix.posSemidef_conjTranspose_mul_self _,
    ⟨collectiveIso_int _,collectiveIso_isometry _ _⟩,
    fun i j => ⟨collectiveFirst_int i j n,collectiveFirst i j n⟩,
    fun _ hd => ⟨collectiveTilt_int hd n,collectiveLaplace hd n⟩⟩

theorem Layers.law (L : Layers) (T : Type) [Fintype T] [DecidableEq T] :
    Law (L.rep T) L.measureEffect :=
  ⟨fun _ => Matrix.posSemidef_conjTranspose_mul_self _,
    ⟨L.measureEffect_int,L.measure_isometry T⟩,
    fun i j => ⟨L.measureFirst_int i j,L.measureFirst i j⟩,
    fun _ hd => ⟨L.measureTilt_int hd,L.measureLaplace hd⟩⟩

namespace Law

variable {R : WordAct T X} {F : (T × T → ℂ) → CMatrix X}

theorem right (h : Law R F) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Law (R.right Y) (fun x => F x ⊗ₖ (1 : CMatrix Y)) := by
  refine ⟨fun x => (h.pos x).kronecker Matrix.PosSemidef.one,?_,?_,?_⟩
  · simpa only [Matrix.one_kronecker_one] using h.total.right (Y := Y)
  · intro i j
    simpa only [Matrix.smul_kronecker,Matrix.add_kronecker,Matrix.one_kronecker_one]
      using! (h.first i j).right (Y := Y)
  · intro D hd
    simpa only [Matrix.smul_kronecker] using! (h.laplace D hd).right (Y := Y)

theorem left (h : Law R F) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Law (R.left Y) (fun x => (1 : CMatrix Y) ⊗ₖ F x) := by
  refine ⟨fun x => Matrix.PosSemidef.one.kronecker (h.pos x),?_,?_,?_⟩
  · simpa only [Matrix.one_kronecker_one] using h.total.left (Y := Y)
  · intro i j
    simpa only [Matrix.kronecker_smul,Matrix.kronecker_add,Matrix.one_kronecker_one]
      using! (h.first i j).left (Y := Y)
  · intro D hd
    simpa only [Matrix.kronecker_smul] using! (h.laplace D hd).left (Y := Y)

theorem restrict {I : Type} [Fintype I] {Y : I → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {S : ∀ i, WordAct T (Y i)}
    {G : ∀ i, (T × T → ℂ) → CMatrix (Y i)} (h : ∀ i, Law (S i) (G i))
    (B : ∀ i, Matrix (Y i) X ℂ) (hb : ∑ i, (B i)ᴴ * B i = 1)
    (hm : ∀ i A, B i * R.act A = (S i).act A * B i) :
    Law R (fun x => ∑ i, (B i)ᴴ * G i x * B i) := by
  refine ⟨fun x => Matrix.posSemidef_sum _ (fun i _ =>
    ((h i).pos x).conjTranspose_mul_mul_same (B i)),?_,?_,?_⟩
  · have ht := Expect.sum Finset.univ fun i => (h i).total.sandwich (B i)
    simpa only [Matrix.mul_one,hb] using ht
  · intro a b
    have ht := Expect.sum Finset.univ fun i => ((h i).first a b).sandwich (B i)
    have hu (i) : (S i).unit a b * B i = B i * R.unit a b :=
      (R.intertwine (S := S i) (B i) (hm i) _).symm
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.mul_assoc,hu,Finset.sum_add_distrib,← Finset.smul_sum] at ht
    rw [hb,show ∑ i, (B i)ᴴ * (B i * R.unit a b) = R.unit a b by
      simp only [← Matrix.mul_assoc,← Matrix.sum_mul,hb,Matrix.one_mul]] at ht
    simpa only [Matrix.mul_assoc] using ht
  · intro D hd
    have ht := Expect.sum Finset.univ fun i => ((h i).laplace D hd).sandwich (B i)
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,← hm,← Finset.smul_sum] at ht
    rw [show ∑ i, (B i)ᴴ * (B i * R.act D⁻¹) = R.act D⁻¹ by
      simp only [← Matrix.mul_assoc,← Matrix.sum_mul,hb,Matrix.one_mul]] at ht
    simpa only [Matrix.mul_assoc] using ht

end Law

theorem Axes.law {k : ℕ} (u : Axes k) (n : ℕ) :
    ∃ F, Law (u.rep n) F := by
  have ht : ∑ s : Finset (Fin n), (u.cut s)ᴴ * u.cut s = 1 := by
    simpa [show u.select + (1-u.select) = 1 by abel,power_one] using u.cut_total n 1
  exact ⟨_,Law.restrict (Y := fun s : Finset (Fin n) => Part k s)
    (fun s => (homogeneous_law (Data k) s.card).right (Other k s)) _ ht u.cut_rep⟩

end QuantumSwitch.Accuracy.Optimal.Moments
