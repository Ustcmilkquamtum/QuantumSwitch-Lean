import Accuracy.Optimal.Moderate.PairScore

/-! # Passing external measurements through the pair cutoff -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n h : ℕ} {T G : Type} [Fintype T] [DecidableEq T]
    {I : Finset (Fin n)} {s : Fin n}

theorem xyCap_left {a : Option (Fin n)} (ha : ∀ i, xy I i ≠ a)
    (h : ℕ) (M : CMatrix T) (v : Wave n T G) :
    xyCap I h ((site (.inl a)).act M v) = (site (.inl a)).act M (xyCap I h v) := by
  apply (group 1).injective
  rw [xyCap_group]
  have he (u : Wave n T G) : group 1 ((site (.inl a)).act M u) =
      (site a).act (M ⊗ₖ (1 : CMatrix T)) (group 1 u) := (group_site_left 1 a M u).symm
  rw [he,he,row_site (xy I) ha,xyCap_group]

theorem xyCap_right {a : Option (Fin n)} (ha : ∀ i, xy I i ≠ a)
    (h : ℕ) (M : CMatrix T) (v : Wave n T G) :
    xyCap I h ((site (.inr a)).act M v) = (site (.inr a)).act M (xyCap I h v) := by
  apply (group 1).injective
  rw [xyCap_group]
  have he (u : Wave n T G) : group 1 ((site (.inr a)).act M u) =
      (site a).act ((1 : CMatrix T) ⊗ₖ M) (group 1 u) := (group_site_right 1 a M u).symm
  rw [he,he,row_site (xy I) ha,xyCap_group]

theorem cell_site {S : Type} [DecidableEq S] (i : S) (a b : T) (v : Vec S T G) :
    cell i a b v = (site i).act (Matrix.single a b 1) v := by
  funext ⟨x,g⟩
  simp [cell_apply,site_apply,Matrix.single_apply,ite_and,ite_mul,eq_comm]

theorem xyCap_last (hs : s ∉ I) (h : ℕ) (v : Wave n T G) :
    xyCap I h (lastTest s v) = lastTest s (xyCap I h v) := by
  have ha (i : Fin I.card) : xy I i ≠ some s :=
    fun he => hs ((Option.some.inj he : inside I i = s) ▸ inside_mem I i)
  have hb (i : Fin I.card) : xy I i ≠ none := by simp [xy]
  simp only [lastTest,link_eq,map_smul,map_sum,cell_site,half,target,
    xyCap_right ha,xyCap_right hb]

variable [Fintype G] [Nonempty T]

omit [Nonempty T] in
theorem xyLoss_last (hs : s ∉ I) (h : ℕ) (v : Wave n T G) :
    xyLoss I h (lastTest s v) ≤ xyLoss I h v := by
  rw [xyLoss,xyCap_last hs,← map_sub]
  exact (R_proj s).bound _

theorem xyLoss_ref {M : CMatrix T} (hp : Mᴴ = M) (hs : M * M = M)
    (I : Finset (Fin n)) (h : ℕ) (v : Wave n T G) :
    xyLoss I h ((site ref).act M v) ≤ xyLoss I h v := by
  have hb (i : Fin I.card) : xy I i ≠ none := by simp [xy]
  rw [xyLoss,ref,xyCap_left hb,← map_sub]
  exact ((site (G := G) (ref : Site n)).projector hp hs).bound (v - xyCap I h v)

end QuantumSwitch.Accuracy.Optimal.Moderate
