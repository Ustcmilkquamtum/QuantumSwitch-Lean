import QuantumSwitch.Haar.Adjoint

/-!
# Dirichlet form in directions transverse to the chosen frame

A weak eigenfunction identity is convenient here. Only first derivatives
of a test function occur, and no completion of the polynomial spaces is
required.
-/

open QIT Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K]
  {f g h : Frame E → ℂ} {ι : K ↪ E}

abbrev Func (E : Type) [Fintype E] [DecidableEq E] := Frame E → ℂ

theorem D_sub (i j : E) (hf : Regular f) (hg : Regular g) :
    D i j (fun V => f V - g V) = fun V => D i j f V - D i j g V :=
  ((hf.hasD i j).sub (hg.hasD i j)).deriv

theorem D_scale (i j : E) (c : ℂ) (hf : Regular f) :
    D i j (fun V => c * f V) = fun V => c * D i j f V := by
  rw [D_mul i j (Regular.const c) hf]
  simp

def energy (ι : K ↪ E) (f g : Func E) : ℂ :=
  ∑ i, ∑ z ∈ unused ι, pairing (D (ι i) z f) (D (ι i) z g)

theorem energy_star (ι : K ↪ E) (f g : Func E) : conj (energy ι f g) = energy ι g f := by
  simp only [energy,map_sum,pairing_swap]

theorem energy_add (ι : K ↪ E) (hf : Regular f) (hg : Regular g) (hh : Regular h) :
    energy ι f (fun V => g V + h V) = energy ι f g + energy ι f h := by
  simp only [energy,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  rw [D_add _ _ hg hh,pairing_add (hf.hasD _ _).continuous_first
    (hg.hasD _ _).continuous_first (hh.hasD _ _).continuous_first]

theorem energy_sub (ι : K ↪ E) (hf : Regular f) (hg : Regular g) (hh : Regular h) :
    energy ι f (fun V => g V - h V) = energy ι f g - energy ι f h := by
  simp only [energy,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  rw [D_sub _ _ hg hh,pairing_sub (hf.hasD _ _).continuous_first
    (hg.hasD _ _).continuous_first (hh.hasD _ _).continuous_first]

theorem energy_scale (ι : K ↪ E) (f : Func E) (c : ℂ) (hg : Regular g) :
    energy ι f (fun V => c * g V) = c * energy ι f g := by
  simp only [energy,D_scale _ _ _ hg,pairing_mul,mul_sum]

theorem energy_sum {A : Type} (ι : K ↪ E) (hf : Regular f) {F : A → Func E} (s : Finset A)
    (hF : ∀ a ∈ s, Regular (F a)) :
    energy ι f (fun V => ∑ a ∈ s, F a V) = ∑ a ∈ s, energy ι f (F a) := by
  unfold energy
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun z _ => ?_
  rw [D_sum _ _ _ hF]
  exact pairing_sum (hf.hasD _ _).continuous_first s
    (F := fun a => D (ι i) z (F a)) (fun a ha => ((hF a ha).hasD _ _).continuous_first)

theorem energy_holo (ι : K ↪ E) (f : Func E) (p : Poly E K) :
    energy ι f (evaluate ι p) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun z hz => ?_
  rw [D_outside ι p _ _ ((mem_unused ι).mp hz)]
  simp [pairing]

/-- Number of directions available outside the frame. -/
def gap (E K : Type) [Fintype E] [Fintype K] : ℝ :=
  (Fintype.card E : ℝ) - Fintype.card K

structure Mode (ι : K ↪ E) (s : ℝ) (f : Func E) : Prop where
  regular : Regular f
  weak : ∀ {g : Func E}, Regular g →
    energy ι g f = ((gap E K + s : ℝ) : ℂ) * pairing g f

namespace Mode
variable {s t : ℝ}

theorem zero (ι : K ↪ E) (s : ℝ) : Mode ι s (fun _ => 0) := by
  exact ⟨Regular.const 0,fun _ => by simp [energy,pairing]⟩

theorem add (hf : Mode ι s f) (hg : Mode ι s g) : Mode ι s (fun V => f V + g V) := by
  refine ⟨hf.regular.add hg.regular,fun {q} hq => ?_⟩
  rw [energy_add _ hq hf.regular hg.regular,hf.weak hq,hg.weak hq,
    pairing_add hq.continuous hf.regular.continuous hg.regular.continuous,mul_add]

theorem scale (hf : Mode ι s f) (c : ℂ) : Mode ι s (fun V => c * f V) := by
  refine ⟨(Regular.const c).mul hf.regular,fun {q} hq => ?_⟩
  rw [energy_scale _ _ _ hf.regular,hf.weak hq,pairing_mul,mul_left_comm]

theorem orthogonal (hf : Mode ι s f) (hg : Mode ι t g) (hne : s ≠ t) :
    pairing f g = 0 := by
  have he := energy_star ι g f
  rw [hf.weak hg.regular,hg.weak hf.regular,map_mul,pairing_swap,Complex.conj_ofReal] at he
  have hn : ((gap E K + s : ℝ) : ℂ) ≠ ((gap E K + t : ℝ) : ℂ) := by
    exact_mod_cast (add_right_injective (gap E K)).ne hne
  exact (mul_eq_zero.mp (show (((gap E K + s : ℝ) : ℂ) - ((gap E K + t : ℝ) : ℂ)) *
    pairing f g = 0 by rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem holo (hf : Mode ι s f) (h : 0 < gap E K) (hs : 0 ≤ s) (p : Poly E K) :
    pairing (evaluate ι p) f = 0 := by
  have he := energy_star ι f (evaluate ι p)
  rw [energy_holo,map_zero,hf.weak (regular_evaluate ι p)] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg h hs).ne')

end Mode
end QuantumSwitch.Haar
