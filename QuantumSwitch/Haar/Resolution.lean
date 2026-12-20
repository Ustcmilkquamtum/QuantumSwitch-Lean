import QuantumSwitch.Haar.Laplacian
import QuantumSwitch.Haar.Gap

/-! # Finite spectral resolution of a function modulo holomorphic polynomials -/

open Finset MvPolynomial
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K]
  {ι : K ↪ E} {m : ℕ} {S : Finset ℝ} {f g : Func E}

def Resolves (ι : K ↪ E) (m : ℕ) (S : Finset ℝ) (f : Func E) : Prop :=
  ∃ p : Poly E K, p.IsHomogeneous (m-1) ∧ (m = 0 → p = 0) ∧
    ∃ F : ℝ → Func E, (∀ s ∈ S, Mode ι s (F s)) ∧
      ∀ V, f V = evaluate ι p V + ∑ s ∈ S, F s V

namespace Resolves

theorem zero (ι : K ↪ E) (m : ℕ) (S : Finset ℝ) : Resolves ι m S (fun _ => 0) := by
  exact ⟨0,isHomogeneous_zero _ _ _,fun _ => rfl,fun _ _ => 0,
    fun s _ => Mode.zero ι s,by simp [evaluate]⟩

theorem add (hf : Resolves ι m S f) (hg : Resolves ι m S g) :
    Resolves ι m S (fun V => f V + g V) := by
  obtain ⟨p,hp,hz,F,hF,he⟩ := hf
  obtain ⟨q,hq,hw,G,hG,hk⟩ := hg
  refine ⟨p+q,hp.add hq,fun h => by rw [hz h,hw h,add_zero],
    fun s V => F s V + G s V,fun s hs => (hF s hs).add (hG s hs),?_⟩
  intro V
  dsimp only
  rw [he,hk,sum_add_distrib]
  simp only [evaluate,map_add]
  abel

theorem scale (hf : Resolves ι m S f) (c : ℂ) : Resolves ι m S (fun V => c * f V) := by
  obtain ⟨p,hp,hz,F,hF,he⟩ := hf
  refine ⟨c • p,homogeneous_smul hp c,fun h => by rw [hz h,smul_zero],
    fun s V => c * F s V,fun s hs => (hF s hs).scale c,?_⟩
  intro V
  dsimp only
  rw [he,mul_add,mul_sum]
  simp only [evaluate,map_smul,smul_eq_mul]

theorem sum {A : Type} (I : Finset A) {F : A → Func E}
    (hF : ∀ i ∈ I, Resolves ι m S (F i)) :
    Resolves ι m S (fun V => ∑ i ∈ I, F i V) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero ι m S
  | @insert a I ha ih =>
    simp only [sum_insert ha]
    exact (hF a (mem_insert_self _ _)).add (ih (fun i hi => hF i (mem_insert_of_mem hi)))

theorem single {p : Poly E K} {s : ℝ} (hs : s ∈ S) (hp : p.IsHomogeneous (m-1))
    (h₀ : m = 0 → p = 0) (h : Mode ι s (fun V => f V - evaluate ι p V)) :
    Resolves ι m S f := by
  classical
  refine ⟨p,hp,h₀,fun t => if t = s then fun V => f V - evaluate ι p V else fun _ => 0,?_,?_⟩
  · intro t ht
    by_cases he : t = s
    · subst t; simpa using h
    simpa only [ite_eq_right he] using Mode.zero ι t
  intro V
  simp [ite_apply,hs]

end Resolves
end QuantumSwitch.Haar
