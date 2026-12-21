import Accuracy.Optimal.Moderate.Imprint

/-! # Row restrictions on the unused or used flags -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

def bandAt (c : Pattern n) (a d : Bit) := Finset.univ.filter fun t => c t = live a d

@[simp] theorem mem_bandAt (c : Pattern n) (a d : Bit) (t : Fin n) :
    t ∈ bandAt c a d ↔ c t = live a d := by simp [bandAt]

theorem band_disjoint (c : Pattern n) (hn : a ≠ b ∨ d ≠ j) :
    Disjoint (bandAt c a d) (bandAt c b j) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  have he := ((mem_bandAt _ _ _ _).mp ht).symm.trans ((mem_bandAt _ _ _ _).mp ht')
  simp only [live,Prod.mk.injEq,Sum.inl.injEq] at he
  exact hn.elim (fun h => h he.1) (fun h => h he.2.2)

def Stable (a : Bit) (r : Bit → ℕ) (v : Dense k n G) : Prop :=
  ∀ c d, row (ys (bandAt c a d)) (r d) (cloud c v) = cloud c v

theorem stable_sum {L : Type} (s : Finset L) {U : L → Dense k n G}
    (h : ∀ i ∈ s, Stable a r (U i)) : Stable a r (∑ i ∈ s, U i) := by
  intro c d
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi c d

def trimBand (a d : Bit) (h : ℕ) : Module.End ℂ (Dense k n G) where
  toFun v := render (fun c => row (ys (bandAt c a d)) h (cloud c v))
  map_add' _ _ := by apply cloud_ext; intro c; simp only [cloud_render,map_add]
  map_smul' _ _ := by apply cloud_ext; intro c; simp only [cloud_render,map_smul,RingHom.id_apply]

theorem cloud_trimBand (a d : Bit) (h : ℕ) (c : Pattern n) (v : Dense k n G) :
    cloud c (trimBand a d h v) = row (ys (bandAt c a d)) h (cloud c v) :=
  cloud_render c (fun y => row (ys (bandAt y a d)) h (cloud y v))

theorem trim_commute (hn : a ≠ b ∨ d ≠ j) (v : Dense k n G) :
    trimBand a d h (trimBand b j g v) = trimBand b j g (trimBand a d h v) := by
  apply cloud_ext
  intro c
  simp only [cloud_trimBand,y_rows_independent (band_disjoint c hn)]

def screened (a : Bit) (r : Bit → ℕ) : Module.End ℂ (Dense k n G) :=
  trimBand a 0 (r 0) * trimBand a 1 (r 1)

theorem stable_iff : Stable a r v ↔ ∀ d, trimBand a d (r d) v = v := by
  refine ⟨fun h d => cloud_ext (fun c => (cloud_trimBand a d (r d) c v).trans (h c d)),?_⟩
  intro h c d
  rw [← cloud_trimBand,h]

theorem Stable.screen (h : Stable a r v) : screened a r v = v := by
  rw [screened,Module.End.mul_apply,stable_iff.mp h 1,stable_iff.mp h 0]

theorem Stable.screened_other (h : Stable a r v) (hn : a ≠ b) :
    Stable a r (screened b r v) := by
  rw [stable_iff]
  intro d
  rw [screened,Module.End.mul_apply,trim_commute (.inl hn),trim_commute (.inl hn),stable_iff.mp h d]

variable [Fintype G] [NeZero k]

theorem trim_projector (a d : Bit) (h : ℕ) :
    Projector (trimBand a d h : Module.End ℂ (Dense k n G)) where
  adjoint u v := by
    rw [cloud_overlap,cloud_overlap]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cloud_trimBand,cloud_trimBand,(row_projector _ _).adjoint]
  square v := by
    apply cloud_ext
    intro c
    rw [cloud_trimBand,cloud_trimBand,(row_projector _ _).square]

theorem stable_screened (a : Bit) (r : Bit → ℕ) (v : Dense k n G) :
    Stable a r (screened a r v) := by
  rw [stable_iff]
  intro d
  rcases (show d = 0 ∨ d = 1 by fin_cases d <;> decide) with rfl|rfl
  · rw [screened,Module.End.mul_apply,(trim_projector _ _ _).square]
  · rw [screened,Module.End.mul_apply,trim_commute (.inr (by decide)),(trim_projector _ _ _).square]

theorem screened_projector (a : Bit) (r : Bit → ℕ) :
    Projector (screened a r : Module.End ℂ (Dense k n G)) where
  adjoint u v := by
    rw [screened,Module.End.mul_apply,Module.End.mul_apply,(trim_projector _ _ _).adjoint,
      (trim_projector _ _ _).adjoint,trim_commute (.inr (by decide))]
  square v := (stable_screened a r v).screen

theorem screened_loss (a : Bit) (r : Bit → ℕ) (v : Dense k n G) :
    weight (v - screened a r v) ≤
      2 * (weight (v - trimBand a 0 (r 0) v) + weight (v - trimBand a 1 (r 1) v)) := by
  let L := (trimBand a 0 (r 0) : Module.End ℂ (Dense k n G))
  let M := (trimBand a 1 (r 1) : Module.End ℂ (Dense k n G))
  have he : v - screened a r v = (v - L v) + L (v - M v) := by
    rw [map_sub]
    change v - L (M v) = _
    abel
  rw [he]
  exact (weight_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((trim_projector _ _ _).bound _)) (by norm_num))


end QuantumSwitch.Accuracy.Optimal.Moderate
