import Accuracy.Optimal.Moments.Samples

/-!
# A single coefficient space for a finite polynomial vector

All entries use the same row labels and a common degree cutoff.
The expansion is pointwise on every complex matrix, including
nonunitary matrices used for the exponential estimates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix MvPolynomial Haar

namespace Layers

variable (T : Type) [Fintype T] [DecidableEq T]

def fullList (q : ℕ) : Layers where
  labels := Register.of (Σ n : Fin (q+1), Words n.val T)
  degree x := x.1.val

def fullRows (q : ℕ) : (fullList T q).Rows T := fun x => x.2

def monomial (q : ℕ) (p : (fullList T q).Space T) : Haar.Poly T T :=
  mon (fullRows T q p.1) p.2

variable {T} {q : ℕ}

theorem monomial_eval (A : CMatrix T) (p : (fullList T q).Space T) :
    Haar.value A (monomial T q p) = readAt (fullRows T q) A () p := by
  simp only [monomial,mon,map_prod,value_X]
  rfl

theorem homogeneous_span {d : ℕ} (h : d ≤ q) (p : Haar.Poly T T)
    (hp : p.IsHomogeneous d) :
    p ∈ Submodule.span ℂ (Set.range (monomial T q)) := by
  refine mon_induction (Submodule.zero_mem _)
    (fun _ _ hx hy => Submodule.add_mem _ hx hy)
    (fun c _ hx => Submodule.smul_mem _ c hx) ?_ hp
  intro a b
  apply Submodule.subset_span
  let r : (fullList T q).labels :=
    (⟨⟨d, Nat.lt_succ_of_le h⟩,a⟩ : Σ n : Fin (q+1), Words n.val T)
  exact ⟨⟨r,b⟩,rfl⟩

theorem polynomial_span (p : Haar.Poly T T) (h : p.totalDegree ≤ q) :
    p ∈ Submodule.span ℂ (Set.range (monomial T q)) := by
  rw [← sum_homogeneousComponent p]
  apply Submodule.sum_mem
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact homogeneous_span (d := i) (by omega) _ (homogeneousComponent_isHomogeneous _ _)

theorem expand {E : Type} [Fintype E] (p : E → Haar.Poly T T) :
    ∃ (L : Layers) (a : L.Rows T) (M : Matrix (L.Space T) E ℂ),
    ∀ (A : CMatrix T) (x : E), Haar.value A (p x) = sample a M A x := by
  let q := Finset.univ.sup fun x => (p x).totalDegree
  have h (x : E) := polynomial_span (q := q) (p x)
    (Finset.le_sup (f := fun y => (p y).totalDegree) (Finset.mem_univ x))
  choose c hc using fun x => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h x)
  refine ⟨fullList T q,fullRows T q,Matrix.of (fun i x => c x i),?_⟩
  intro A x
  rw [← hc x,sample,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,monomial_eval,Matrix.of_apply,mul_comm]

end Layers

section Polynomial
variable {T E : Type}

def Algebraic (f : CMatrix T → ℂ) : Prop :=
  ∃ p : Haar.Poly T T, ∀ A, f A = Haar.value A p

theorem Algebraic.const (z : ℂ) : Algebraic (T := T) (fun _ => z) :=
  ⟨C z,fun _ => by simp [Haar.value]⟩

theorem Algebraic.entry (i j : T) : Algebraic (T := T) (fun A => A i j) :=
  ⟨X (i,j),fun _ => by simp⟩

theorem Algebraic.add {f g : CMatrix T → ℂ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun A => f A + g A) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p+r, fun _ => by simp only [map_add,hp,hr]⟩

theorem Algebraic.mul {f g : CMatrix T → ℂ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun A => f A * g A) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p*r, fun _ => by simp only [map_mul,hp,hr]⟩

theorem Algebraic.sum {I : Type} (s : Finset I) {f : I → CMatrix T → ℂ}
    (h : ∀ i, Algebraic (f i)) : Algebraic (fun A => ∑ i ∈ s, f i A) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i, fun A => by rw [map_sum]; simp only [hp]⟩

theorem realize [Fintype T] [DecidableEq T] [Fintype E] (f : CMatrix T → E → ℂ)
    (hf : ∀ x, Algebraic (fun A => f A x)) :
    ∃ (L : Layers) (a : L.Rows T) (M : Matrix (L.Space T) E ℂ),
    ∀ A, f A = Layers.sample a M A := by
  choose p hp using hf
  obtain ⟨L,a,M,h⟩ := Layers.expand p
  exact ⟨L,a,M, fun A => funext fun x => (hp x A).trans (h A x)⟩

end Polynomial
end QuantumSwitch.Accuracy.Optimal.Moments
