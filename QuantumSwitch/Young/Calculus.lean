import QuantumSwitch.Young.Diagram

/-! # Spectral multipliers on integral content words -/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E F : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x y : Fin n → ℝ} {v w : E → ℂ}

theorem Joint.orthogonal (e : Joint ρ x v) (e' : Joint ρ y w) (h : UnitaryRep ρ)
    (hne : x ≠ y) : star v ⬝ᵥ w = 0 := by
  by_contra h₀
  apply hne
  funext i
  have a := hermitian_pair (h.x i).eq v w
  rw [e i, e' i, dotProduct_smul, star_smul, star_trivial (x i), smul_dotProduct] at a
  exact smul_left_injective ℝ h₀ a.symm

/-- The joint eigenvectors test equality even for rectangular matrices. -/
theorem ext_joint (h : UnitaryRep ρ) {A B : Matrix F E ℂ}
    (he : ∀ (x : Fin n → ℝ) (v : E → ℂ), v ≠ 0 → Joint ρ x v → A *ᵥ v = B *ᵥ v) :
    A = B := by
  let U := QIT.jointUnitary h.x (commuting ρ)
  have hU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hab : A * U.val = B * U.val := by
    ext i j
    exact congrFun (he _ _ (vec_ne h j) (vec_joint h j)) i
  calc
    A = A * U.val * U.valᴴ := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = B := by rw [hab, Matrix.mul_assoc, hU, Matrix.mul_one]

theorem resolve (h : UnitaryRep ρ) :
    ∑ a, vecMulVec (vec h a) (star (vec h a)) = 1 := by
  let U := QIT.jointUnitary h.x (commuting ρ)
  refine Eq.trans ?_ (Matrix.mem_unitaryGroup_iff.mp U.property)
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

def spectral (h : UnitaryRep ρ) (f : (Fin n → ℤ) → ℂ) : Matrix E E ℂ :=
  ∑ a, f (word (row h a)) • vecMulVec (vec h a) (star (vec h a))

theorem spectral_apply (h : UnitaryRep ρ) (f : (Fin n → ℤ) → ℂ)
    (e : Joint ρ x v) : spectral h f *ᵥ v = f (word x) • v := by
  calc
    _ = f (word x) • ((∑ a, vecMulVec (vec h a) (star (vec h a))) *ᵥ v) := by
      rw [spectral, sum_mulVec, sum_mulVec, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_mulVec]
      by_cases he : row h a = x
      · rw [he]
      rw [vecMulVec_mulVec, (vec_joint h a).orthogonal e h he]
      simp
    _ = _ := by rw [resolve, one_mulVec]

theorem spectral_adjoint (h : UnitaryRep ρ) (f : (Fin n → ℤ) → ℂ) :
    (spectral h f)ᴴ = spectral h (fun x => star (f x)) := by
  rw [spectral, spectral, conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star]

theorem spectral_mul (h : UnitaryRep ρ) (f g : (Fin n → ℤ) → ℂ) :
    spectral h f * spectral h g = spectral h (fun z => f z * g z) := by
  apply ext_joint h
  intro x v _ e
  rw [← mulVec_mulVec, spectral_apply h g e, mulVec_smul, spectral_apply h f e,
    spectral_apply h _ e, smul_smul, mul_comm]

theorem spectral_natural [Fintype F] [DecidableEq F]
    {σ : Perm (Fin n) →* Matrix F F ℂ} (h : UnitaryRep ρ) (h' : UnitaryRep σ)
    (D : Matrix F E ℂ) (hd : ∀ i, X σ i * D = D * X ρ i) (f : (Fin n → ℤ) → ℂ) :
    spectral h' f * D = D * spectral h f := by
  apply ext_joint h
  intro x v _ e
  have e' : Joint σ x (D *ᵥ v) := by
    intro i
    rw [mulVec_mulVec, hd, ← mulVec_mulVec, e i, mulVec_smul]
  rw [← mulVec_mulVec, ← mulVec_mulVec, spectral_apply h' f e', spectral_apply h f e, mulVec_smul]

open Classical in
def cut (h : UnitaryRep ρ) (p : (Fin n → ℤ) → Prop) : Matrix E E ℂ :=
  spectral h fun z => if p z then 1 else 0

theorem cut_apply (h : UnitaryRep ρ) (p : (Fin n → ℤ) → Prop)
    (e : Joint ρ x v) [Decidable (p (word x))] :
    cut h p *ᵥ v = if p (word x) then v else 0 := by
  rw [cut, spectral_apply _ _ e]
  split_ifs <;> simp_all only [one_smul, zero_smul]

theorem cut_adjoint (h : UnitaryRep ρ) (p : (Fin n → ℤ) → Prop) :
    (cut h p)ᴴ = cut h p := by
  unfold cut
  rw [spectral_adjoint]
  congr 1
  funext z
  split <;> simp

theorem cut_square (h : UnitaryRep ρ) (p : (Fin n → ℤ) → Prop) :
    cut h p * cut h p = cut h p := by
  unfold cut
  rw [spectral_mul]
  congr 1
  funext z
  split <;> simp

end QuantumSwitch.Young
