import QuantumSwitch.Haar.Projection
import QuantumSwitch.Haar.Blocks

/-! # Orthogonal polynomial projections and the best approximation property -/

open QIT Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {ι : K ↪ E} {f g h k : Func E}

structure Projects (ι : K ↪ E) (f g : Func E) : Prop where
  cont : Continuous f
  poly : ∃ p, g = evaluate ι p
  test : ∀ q, pairing (evaluate ι q) (f-g) = 0

namespace Projects

theorem out (h : Projects ι f g) : Continuous g :=
  h.poly.elim fun p he => he.symm ▸ (regular_evaluate ι p).continuous

theorem zero (ι : K ↪ E) : Projects ι 0 0 :=
  ⟨continuous_const,⟨0,by ext; simp [evaluate]⟩,fun _ => by simp [pairing]⟩

theorem add (h₁ : Projects ι f g) (h₂ : Projects ι h k) :
    Projects ι (f+h) (g+k) := by
  refine ⟨h₁.cont.add h₂.cont,?_,fun q => ?_⟩
  · obtain ⟨p,rfl⟩ := h₁.poly
    obtain ⟨r,rfl⟩ := h₂.poly
    exact ⟨p+r,by ext; simp [evaluate]⟩
  rw [show f+h-(g+k) = f-g+(h-k) by abel]
  exact (pairing_add (regular_evaluate ι q).continuous
    (h₁.cont.sub h₁.out) (h₂.cont.sub h₂.out)).trans (by rw [h₁.test,h₂.test,zero_add])

theorem smul (h : Projects ι f g) (c : ℂ) : Projects ι (c • f) (c • g) := by
  refine ⟨continuous_const.smul h.cont,?_,fun q => ?_⟩
  · obtain ⟨p,rfl⟩ := h.poly
    exact ⟨c • p,by ext; simp [evaluate]⟩
  rw [← smul_sub]
  exact (pairing_mul _ (f-g) c).trans (by rw [h.test,mul_zero])

theorem sub (h₁ : Projects ι f g) (h₂ : Projects ι h k) :
    Projects ι (f-h) (g-k) := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))

theorem sum {A : Type} {F G : A → Func E} (s : Finset A)
    (h : ∀ i ∈ s, Projects ι (F i) (G i)) : Projects ι (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero ι
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem pythagoras (h : Projects ι f g) : mass f = mass g + mass (f-g) := by
  have ha : pairing g (f-g) = 0 := h.poly.elim fun p he => by rw [he]; rw [he] at h; exact h.test p
  have hb : pairing (f-g) g = 0 := by rw [← pairing_swap,ha,map_zero]
  have hc := h.cont.sub h.out
  have he : pairing g f = pairing g g := by
    exact sub_eq_zero.mp ((pairing_sub h.out h.cont h.out).symm.trans ha)
  have hd : pairing (f-g) f = pairing (f-g) (f-g) := by
    exact (pairing_sub hc h.cont h.out).trans (by rw [hb,sub_zero]) |>.symm
  have hr : pairing f f = pairing g g + pairing (f-g) (f-g) := by
    rw [← hd,← he,← pairing_swap f g,← pairing_swap f (f-g),← map_add]
    have hi : pairing f (g + (f-g)) = pairing f g + pairing f (f-g) :=
      pairing_add h.cont h.out hc
    rw [← hi,show g + (f-g) = f by abel, pairing_swap]
  rw [← pairing_mass,hr,Complex.add_re,pairing_mass,pairing_mass]

theorem le (h : Projects ι f g) : mass g ≤ mass f := by
  rw [h.pythagoras]; exact le_add_of_nonneg_right (mass_nonneg _)

theorem best (h : Projects ι f g) (p : Poly E K) : mass (f-g) ≤ mass (f-evaluate ι p) := by
  have h₀ : Projects ι (evaluate ι p) (evaluate ι p) :=
    ⟨(regular_evaluate ι p).continuous, ⟨p,rfl⟩, fun _ => by simp [pairing]⟩
  rw [(h.sub h₀).pythagoras,sub_sub_sub_cancel_right]
  exact le_add_of_nonneg_left (mass_nonneg _)

end Projects

variable [Fintype K] [DecidableEq K] {n : ℕ}

theorem Projects.estimate (h : Projects ι f g) (hd : Fintype.card K < Fintype.card E)
    {F : K → E → Poly E K} (hF : ∀ i a, (F i a).IsHomogeneous n)
    (he : f = contraction ι F) :
    gap E K * mass (f-g) ≤ ∑ i, ∑ a, mass (evaluate ι (F i a)) := by
  obtain ⟨p,_,_,_,hb⟩ := conjugate_projection ι hd hF
  rw [he] at h ⊢
  have hg : 0 < gap E K := sub_pos.mpr (by exact_mod_cast hd)
  exact (mul_le_mul_of_nonneg_left (h.best p) hg.le).trans hb

def oneBra (ι : K ↪ E) (x : E × K) (p : Poly E K) : Func E :=
  fun U => conj (U.val x.1 (ι x.2)) * evaluate ι p U

omit [Fintype K] [DecidableEq K] in
theorem oneBra_regular (ι : K ↪ E) (x : E × K) (p : Poly E K) :
    Regular (oneBra ι x p) :=
  (Regular.entry _ _).conj.mul (regular_evaluate ι p)

theorem project_entry (ι : K ↪ E) (x : E × K) (hd : Fintype.card K < Fintype.card E)
    {p : Poly E K} (hp : p.IsHomogeneous n) :
    ∃ q : Poly E K, q.IsHomogeneous (n-1) ∧ (n = 0 → q = 0) ∧
      Projects ι (oneBra ι x p) (evaluate ι q) := by
  have hg : 0 < gap E K := sub_pos.mpr (by exact_mod_cast hd)
  obtain ⟨q,hq,h₀,F,hF,he⟩ := resolved_entry ι hg x.1 x.2 hp
  refine ⟨q,hq,h₀,(oneBra_regular ι x p).continuous,⟨q,rfl⟩,?_⟩
  exact (gap_bound (oneBra_regular ι x p) hg (fun _ hs => rate_nonneg hs) hF he).1

end QuantumSwitch.Haar
